//! Controlling runs from outside the interpreter (C5 plan, A1–A4).
//!
//! A [`Halt`] asks a run to stop: an MCP cancellation. [`Slots`] bound how many runs execute at
//! once. Neither is the language's `cancel`, a task-level request delivered at yield points
//! (spec §6.1). Neither is the native runtime's wake permits (C4 plan, B6).

use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::time::{Duration, Instant};

/// The stack of a thread that runs an interpreter machine off the codebase worker: the
/// worker's own size (deep values are shown and compared recursively).
pub const RUN_STACK: usize = 256 << 20;

/// How often a slot waiter re-checks its `Halt` (a `Halt` cannot notify the slots' condvar).
const POLL: Duration = Duration::from_millis(20);

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

#[derive(Default)]
struct HaltInner {
    flag: AtomicBool,
    /// The halts a request also requests ([`Halt::link`]), by link id.
    lock: Mutex<Links>,
    cv: Condvar,
}

#[derive(Default)]
struct Links {
    next: u64,
    to: Vec<(u64, Halt)>,
}

/// A request, from another thread, that a run stop. Clones share one flag. Once requested it
/// stays requested, unless it is cleared with [`Halt::take`].
#[derive(Clone, Default)]
pub struct Halt(Arc<HaltInner>);

impl std::fmt::Debug for Halt {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Halt({})", self.is_requested())
    }
}

impl Halt {
    pub fn new() -> Halt {
        Halt::default()
    }

    /// Asks the run to stop, and wakes it if it sleeps in [`Halt::sleep`]. Every halt linked
    /// from this one is requested too.
    pub fn request(&self) {
        self.0.flag.store(true, Ordering::SeqCst);
        let g = lock(&self.0.lock);
        self.0.cv.notify_all();
        for (_, to) in &g.to {
            to.request();
        }
    }

    /// Until the guard drops, a request of `self` also requests `to` (at once, if `self` is
    /// already requested). Panics if the link would close a cycle.
    pub fn link(&self, to: &Halt) -> Link {
        // A cycle would deadlock `request`, which holds each halt's lock while requesting its
        // targets. The check is not atomic with the push below: two links made at once could
        // close a cycle unseen. The links made today form a fixed DAG (request → interrupt →
        // sub-run), so this guards against a new cyclic use, not a race.
        assert!(
            !to.reaches(self),
            "Halt::link would form a cycle: a request would deadlock"
        );
        let mut g = lock(&self.0.lock);
        let id = g.next;
        g.next += 1;
        // Checked under the lock `request` takes after setting the flag: no request is missed.
        if self.is_requested() {
            drop(g);
            to.request();
        } else {
            g.to.push((id, to.clone()));
        }
        Link {
            from: self.clone(),
            id,
        }
    }

    /// Whether a request of `self` reaches `target`: `self` is `target`, or a halt it links to
    /// reaches it. Takes one halt's lock at a time, never two.
    fn reaches(&self, target: &Halt) -> bool {
        let mut seen: Vec<*const HaltInner> = Vec::new();
        let mut work = vec![self.clone()];
        while let Some(h) = work.pop() {
            if Arc::ptr_eq(&h.0, &target.0) {
                return true;
            }
            let p = Arc::as_ptr(&h.0);
            if seen.contains(&p) {
                continue;
            }
            seen.push(p);
            let next: Vec<Halt> = lock(&h.0.lock).to.iter().map(|(_, t)| t.clone()).collect();
            work.extend(next);
        }
        false
    }

    pub fn is_requested(&self) -> bool {
        self.0.flag.load(Ordering::SeqCst)
    }

    /// Whether a request is pending, clearing it. A debug session's interrupt is one per step.
    /// A debug interrupt's `Halt` must never also be a `Config.halt`: a `take` would swallow a
    /// cancellation.
    pub fn take(&self) -> bool {
        self.0.flag.swap(false, Ordering::SeqCst)
    }

    /// Sleeps for `d`, or less if a halt is requested meanwhile. Returns whether one was.
    pub fn sleep(&self, d: Duration) -> bool {
        let Some(end) = Instant::now().checked_add(d) else {
            let mut g = lock(&self.0.lock);
            while !self.is_requested() {
                g = self.0.cv.wait(g).unwrap_or_else(|e| e.into_inner());
            }
            return true;
        };
        let mut g = lock(&self.0.lock);
        loop {
            if self.is_requested() {
                return true;
            }
            let now = Instant::now();
            if now >= end {
                return false;
            }
            g = self
                .0
                .cv
                .wait_timeout(g, end - now)
                .unwrap_or_else(|e| e.into_inner())
                .0;
        }
    }
}

/// A [`Halt::link`]; dropping it unlinks. After the drop returns, no request of the source
/// reaches the target any more.
pub struct Link {
    from: Halt,
    id: u64,
}

impl Drop for Link {
    fn drop(&mut self) {
        lock(&self.from.0.lock).to.retain(|(i, _)| *i != self.id);
    }
}

struct SlotState {
    running: usize,
    /// Tickets waiting for a slot, first come first served.
    queue: VecDeque<u64>,
    next: u64,
}

struct SlotsInner {
    max: usize,
    state: Mutex<SlotState>,
    cv: Condvar,
}

/// At most `max` runs execute at once (the eval pool's size, C5 plan A1). Runs wait in arrival
/// order. Clones share the gate.
#[derive(Clone)]
pub struct Slots(Arc<SlotsInner>);

impl Slots {
    pub fn new(max: usize) -> Slots {
        assert!(max > 0, "a pool needs at least one slot");
        Slots(Arc::new(SlotsInner {
            max,
            state: Mutex::new(SlotState {
                running: 0,
                queue: VecDeque::new(),
                next: 0,
            }),
            cv: Condvar::new(),
        }))
    }

    pub fn max(&self) -> usize {
        self.0.max
    }

    /// How many runs hold a slot now.
    pub fn running(&self) -> usize {
        lock(&self.0.state).running
    }

    /// How many runs wait for one.
    pub fn queued(&self) -> usize {
        lock(&self.0.state).queue.len()
    }

    /// Waits for a free slot in arrival order. Returns `None`, leaving the queue, if `halt`
    /// is requested first, and at once if it is already requested.
    pub fn acquire(&self, halt: &Halt) -> Option<Slot> {
        self.wait_turn(halt).then(|| Slot {
            slots: self.clone(),
            held: true,
        })
    }

    fn wait_turn(&self, halt: &Halt) -> bool {
        let mut st = lock(&self.0.state);
        let me = st.next;
        st.next += 1;
        st.queue.push_back(me);
        loop {
            if halt.is_requested() {
                st.queue.retain(|t| *t != me);
                self.0.cv.notify_all();
                return false;
            }
            if st.queue.front() == Some(&me) && st.running < self.0.max {
                st.queue.pop_front();
                st.running += 1;
                self.0.cv.notify_all();
                return true;
            }
            st = self
                .0
                .cv
                .wait_timeout(st, POLL)
                .unwrap_or_else(|e| e.into_inner())
                .0;
        }
    }

    fn release(&self) {
        let mut st = lock(&self.0.state);
        st.running -= 1;
        self.0.cv.notify_all();
    }
}

/// A held slot; dropping it frees the slot.
pub struct Slot {
    slots: Slots,
    held: bool,
}

impl Slot {
    /// Gives the slot back while the run is paused (a debug session waiting for a command).
    pub fn suspend(&mut self) {
        if self.held {
            self.held = false;
            self.slots.release();
        }
    }

    /// Takes a slot again, waiting in line like `acquire`. It cannot be refused.
    pub fn resume(&mut self) {
        let got = self.resume_or(&Halt::new());
        debug_assert!(got);
    }

    /// `resume`, unless `halt` is requested first (then the slot stays given back): whether it
    /// holds the slot.
    pub fn resume_or(&mut self, halt: &Halt) -> bool {
        if !self.held {
            self.held = self.slots.wait_turn(halt);
        }
        self.held
    }
}

impl Drop for Slot {
    fn drop(&mut self) {
        self.suspend();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;
    use std::time::{Duration, Instant};

    #[test]
    #[should_panic(expected = "cycle")]
    fn a_halt_linked_to_itself_is_refused() {
        let a = Halt::new();
        let _l = a.link(&a);
    }

    #[test]
    #[should_panic(expected = "cycle")]
    fn a_link_closing_a_cycle_is_refused() {
        let (a, b, c) = (Halt::new(), Halt::new(), Halt::new());
        let _ab = a.link(&b);
        let _bc = b.link(&c);
        let _ca = c.link(&a);
    }

    #[test]
    fn a_dropped_link_no_longer_counts_toward_a_cycle() {
        let (a, b) = (Halt::new(), Halt::new());
        drop(a.link(&b));
        let _ba = b.link(&a);
        // A diamond is not a cycle.
        let (s, t, u, w) = (Halt::new(), Halt::new(), Halt::new(), Halt::new());
        let _l = (s.link(&t), s.link(&u), t.link(&w), u.link(&w));
        s.request();
        assert!(w.is_requested());
    }

    #[test]
    fn a_halt_is_shared_by_clones_and_take_clears_it() {
        let h = Halt::new();
        let c = h.clone();
        assert!(!c.is_requested());
        h.request();
        assert!(c.is_requested());
        assert!(c.take());
        assert!(!h.is_requested());
        assert!(!h.take());
    }

    #[test]
    fn a_link_forwards_requests_until_it_drops() {
        let (a, b) = (Halt::new(), Halt::new());
        let l = a.link(&b);
        a.request();
        assert!(b.is_requested());
        // Dropped: a request no longer reaches the target.
        let c = Halt::new();
        let d = Halt::new();
        let l2 = c.link(&d);
        drop(l2);
        c.request();
        assert!(!d.is_requested());
        drop(l);
        // Linked from a halt already requested: the target is requested at once.
        let e = Halt::new();
        let _l3 = a.link(&e);
        assert!(e.is_requested());
        // One source, several targets; a request wakes a target's sleeper.
        let (s, t1, t2) = (Halt::new(), Halt::new(), Halt::new());
        let (_x, _y) = (s.link(&t1), s.link(&t2));
        let t = t2.clone();
        let sleeper = std::thread::spawn(move || t.sleep(Duration::from_secs(60)));
        std::thread::sleep(Duration::from_millis(50));
        s.request();
        assert!(sleeper.join().unwrap());
        assert!(t1.is_requested());
    }

    #[test]
    fn a_halted_resume_leaves_the_slot_given_back() {
        let slots = Slots::new(1);
        let mut a = slots.acquire(&Halt::new()).unwrap();
        a.suspend();
        let b = slots.acquire(&Halt::new()).unwrap();
        let h = Halt::new();
        h.request();
        assert!(!a.resume_or(&h));
        assert_eq!(slots.running(), 1);
        drop(b);
        assert!(a.resume_or(&Halt::new()));
        assert_eq!(slots.running(), 1);
        drop(a);
        assert_eq!(slots.running(), 0);
    }

    #[test]
    fn a_halt_wakes_a_sleeper_early() {
        let h = Halt::new();
        let c = h.clone();
        let t = std::thread::spawn(move || {
            let start = Instant::now();
            (c.sleep(Duration::from_secs(60)), start.elapsed())
        });
        std::thread::sleep(Duration::from_millis(100));
        h.request();
        let (woke, took) = t.join().unwrap();
        assert!(woke);
        assert!(took < Duration::from_secs(20), "{took:?}");
        // An unrequested sleep runs its full length and reports no halt.
        assert!(!Halt::new().sleep(Duration::from_millis(10)));
    }

    #[test]
    fn slots_admit_at_most_max_runs_in_arrival_order() {
        let slots = Slots::new(1);
        let first = slots.acquire(&Halt::new()).unwrap();
        assert_eq!(slots.running(), 1);
        let (tx, rx) = mpsc::channel();
        let mut waiters = Vec::new();
        for i in 0..3 {
            let (s, tx) = (slots.clone(), tx.clone());
            waiters.push(std::thread::spawn(move || {
                let _slot = s.acquire(&Halt::new()).unwrap();
                tx.send(i).unwrap();
                std::thread::sleep(Duration::from_millis(20));
            }));
            // Arrival order is the order of `acquire` calls.
            while slots.queued() < i + 1 {
                std::thread::sleep(Duration::from_millis(1));
            }
        }
        assert!(rx.try_recv().is_err(), "no one runs while the slot is held");
        drop(first);
        let order: Vec<usize> = (0..3).map(|_| rx.recv().unwrap()).collect();
        assert_eq!(order, [0, 1, 2]);
        for w in waiters {
            w.join().unwrap();
        }
        assert_eq!(slots.running(), 0);
    }

    #[test]
    fn a_halted_waiter_leaves_the_queue() {
        let slots = Slots::new(1);
        let _held = slots.acquire(&Halt::new()).unwrap();
        let h = Halt::new();
        let (s, c) = (slots.clone(), h.clone());
        let t = std::thread::spawn(move || s.acquire(&c).is_none());
        while slots.queued() < 1 {
            std::thread::sleep(Duration::from_millis(1));
        }
        h.request();
        assert!(t.join().unwrap());
        assert_eq!(slots.queued(), 0);
    }

    #[test]
    fn a_suspended_slot_lets_another_run_in() {
        let slots = Slots::new(1);
        let mut a = slots.acquire(&Halt::new()).unwrap();
        a.suspend();
        assert_eq!(slots.running(), 0);
        let b = slots.acquire(&Halt::new()).unwrap();
        let s = slots.clone();
        let t = std::thread::spawn(move || {
            a.resume(); // waits for b
            let n = s.running();
            drop(a);
            n
        });
        std::thread::sleep(Duration::from_millis(50));
        assert!(!t.is_finished());
        drop(b);
        assert_eq!(t.join().unwrap(), 1);
        assert_eq!(slots.running(), 0);
    }
}
