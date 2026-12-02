//! Switching between tasks: parking, waking, timers and choosing who runs next (spec §7.1).

use std::os::fd::{AsRawFd, RawFd};
use std::time::Duration;

use crate::budget::Fault;
use crate::machine::{DropAt, Machine, Step};
use crate::tasks::{Dir, GroupId, Key, State, Task, TaskId, Wait};

impl Machine<'_, '_, '_> {
    pub(crate) fn task(&self) -> &Task {
        &self.tasks[self.cur as usize]
    }

    pub(crate) fn task_mut(&mut self) -> &mut Task {
        &mut self.tasks[self.cur as usize]
    }

    /// Checks the rule for reaching a yield point (spec §4.4). `Some` replaces the operation.
    /// A drop point first (V7 H29): a drop releases what it held, a mutex included, before the
    /// lock is checked.
    pub(crate) fn yield_point(&mut self) -> Result<Option<Step>, Fault> {
        if self.drop_point(DropAt::Stmt)? {
            return Ok(Some(Step::Go));
        }
        if self.task().lock_depth > 0 {
            return Err(Fault::new(
                "mutex.yield_while_locked",
                "a with-mutex callback reached a yield point (IO, sleep, yield, await, send, \
                 recv, scope, timeout, race or with-mutex)",
            ));
        }
        if let Some(u) = self.interrupt() {
            self.begin_unwind(u);
            return Ok(Some(Step::Go));
        }
        Ok(None)
    }

    /// Asks `t` to stop at its next yield point (spec §6.1), waking it if it waits. A parked
    /// receiver leaves its channel at once: it will never take a value.
    pub(crate) fn request_cancel(&mut self, t: TaskId) {
        let task = &mut self.tasks[t as usize];
        if task.state == State::Done {
            return;
        }
        task.cancel = true;
        self.leave_channel(t);
        self.wake_task(t);
    }

    /// Tells `t`, the owner of a scope whose task faulted, to unwind to the scope at its next
    /// yield point (C2 plan, R9), waking it if it waits. It is not a cancellation of `t`: a
    /// catch point below the scope ends it (N7a).
    pub(crate) fn request_scope_unwind(&mut self, t: TaskId) {
        let task = &mut self.tasks[t as usize];
        if task.state == State::Done {
            return;
        }
        task.scope_fault = true;
        self.leave_channel(t);
        self.wake_task(t);
    }

    /// Cancels the tasks of group `g`, and any spawned into it later.
    pub(crate) fn cancel_children(&mut self, g: GroupId) {
        self.groups[g as usize].cancelled = true;
        for c in self.groups[g as usize].children.clone() {
            self.request_cancel(c);
        }
    }

    /// Makes `t` runnable.
    pub(crate) fn ready(&mut self, t: TaskId) {
        self.tasks[t as usize].state = State::Runnable;
        self.runnable.push(t);
    }

    /// Parks the current task on `w`. A `Retry` rewinds the pc, so the waiting statement runs
    /// again when the task wakes; a group wait resumes through `resume`.
    pub(crate) fn park(&mut self, w: Wait) {
        match w {
            Wait::Retry(..) => self.frame().pc -= 1,
            Wait::Group(_) | Wait::Drain(_) | Wait::Orphans => {}
        }
        let key = w.key();
        if matches!(key, Key::Sock(..)) {
            self.sock_keys.insert(key);
        }
        if let Key::Resolve(t) = key {
            self.resolve_waits.insert(t);
        }
        if key != Key::Timer {
            self.waiters.entry(key).or_default().push(self.cur);
        }
        self.task_mut().state = State::Parked(w);
    }

    /// Wakes the current task at clock time `at`.
    pub(crate) fn set_timer(&mut self, at: u64) {
        let t = self.cur;
        self.task_mut().timer = Some(at);
        self.timers.insert((at, t));
    }

    /// Wakes the current task at `at`, but only once nothing else can run at that instant.
    pub(crate) fn set_deadline(&mut self, at: u64) {
        let t = self.cur;
        self.task_mut().timer = Some(at);
        self.deadlines.insert((at, t));
    }

    /// Drops the current task's pending late timer, if any, so none is left behind.
    pub(crate) fn clear_deadline(&mut self) {
        let t = self.cur;
        if let Some(at) = self.task_mut().timer.take() {
            self.deadlines.remove(&(at, t));
        }
    }

    /// Makes a parked task runnable. Wakes may be spurious: every wait re-checks its condition.
    pub(crate) fn wake_task(&mut self, t: TaskId) {
        if let State::Parked(w) = self.tasks[t as usize].state {
            if matches!(w, Wait::Group(_) | Wait::Drain(_) | Wait::Orphans) {
                self.tasks[t as usize].resume = Some(w);
            }
            self.ready(t);
        }
    }

    /// Wakes every task parked on `key`.
    pub(crate) fn wake(&mut self, key: Key) {
        if matches!(key, Key::Sock(..)) {
            self.sock_keys.remove(&key);
        }
        if let Key::Resolve(t) = key {
            self.resolve_waits.remove(&t);
        }
        for t in self.waiters.remove(&key).unwrap_or_default() {
            if matches!(self.tasks[t as usize].state, State::Parked(w) if w.key() == key) {
                self.wake_task(t);
            }
        }
    }

    /// Resumes a task woken from `w`.
    pub(crate) fn resume(&mut self, w: Wait) -> Result<Step, Fault> {
        match w {
            Wait::Retry(..) => Ok(Step::Go),
            Wait::Group(g) => self.group_wait(g),
            Wait::Drain(g) => self.drain(g),
            Wait::Orphans if self.live == 1 => match self.result.take() {
                Some(Ok(v)) => Ok(Step::Finished(v)),
                Some(Err(f)) => Ok(Step::Failed(f)),
                None => Err(Fault::internal("the entry waited without its value")),
            },
            Wait::Orphans => Ok(Step::Park(Wait::Orphans)),
        }
    }

    /// Wakes the tasks whose timers are due.
    fn fire_timers(&mut self) {
        let now = self.clock.now();
        while let Some(&(at, t)) = self.timers.first() {
            if at > now {
                break;
            }
            self.timers.pop_first();
            if self.tasks[t as usize].timer == Some(at) {
                self.tasks[t as usize].timer = None;
                self.wake_task(t);
            }
        }
    }

    /// Wakes the tasks whose late timers are due: only one if `one`. The earliest deadline goes
    /// first, and among equal ones the newest task: an inner `timeout` expires before the one
    /// around it.
    fn fire_deadlines(&mut self, one: bool) {
        let now = self.clock.now();
        while let Some(&(first, _)) = self.deadlines.first() {
            if first > now {
                break;
            }
            let Some(&(at, t)) = self.deadlines.range(..=(first, TaskId::MAX)).next_back() else {
                break;
            };
            self.deadlines.remove(&(at, t));
            if self.tasks[t as usize].timer == Some(at) {
                self.tasks[t as usize].timer = None;
                self.wake_task(t);
                if one {
                    break;
                }
            }
        }
    }

    /// Expires the `within`s whose deadlines are due (N7a): if `one`, only those due at the
    /// earliest instant that expires one. Late timers, as `timeout`'s (`fire_deadlines`), but
    /// every `within` due at that instant expires together, so among withins due at the same
    /// instant the outermost wins: the task's next yield point unwinds to its outermost expired
    /// one (`interrupt`), and nested withins with equal deadlines give `(None)`, as natively
    /// (runtime.c, rt_p_within). Withins of several tasks due at one instant wake them together.
    ///
    /// On the virtual clock `schedule` fires late timeouts (`fire_deadlines`) before withins, so
    /// a timeout due at the same instant as a within around it ends first: `(within 50 (fn ()
    /// (timeout 50 f)))` is `(Some (None))` here, but `(None)` natively, where the within wins.
    /// A known gap (tests/catch.rs, `same_instant_within_around_timeout`).
    fn fire_withins(&mut self, one: bool) {
        let now = self.clock.now();
        let mut fired = None;
        while let Some(&(at, id)) = self.within_deadlines.first() {
            if at > now || fired.is_some_and(|f| at > f) {
                break;
            }
            self.within_deadlines.pop_first();
            if self.expire_within(id) && one {
                fired = Some(at);
            }
        }
    }

    /// Chooses the next task, with the seeded generator, and switches to it. When none is
    /// runnable, one late timer fires, then time moves to the next timer of either kind; with
    /// no timer at all, every task is blocked.
    ///
    /// While a task waits on a socket (N4 plan A18), the sockets are polled: without waiting
    /// when some task can run, otherwise in slices of at most 50 ms until a timer is due, the
    /// run is halted or its deadline passes. Waiting on the network is not a deadlock, and the
    /// virtual clock follows real time meanwhile (`Clock::net_tick`). A name resolution in
    /// progress (`Key::Resolve`) is a network wait too: a lookup by name makes the virtual clock
    /// follow real time, like a socket wait (a refinement of A18), and is not a deadlock. Its
    /// thread can't wake a poll, so the slices are then at most 5 ms.
    pub(crate) fn schedule(&mut self) -> Result<(), Fault> {
        loop {
            let socks = self.sock_waits_waking_closed();
            let resolving = self.resolving();
            let net = !socks.is_empty() || resolving;
            self.clock.net_tick(net);
            // Polling on every switch would slow yield-heavy code: at most once per ms.
            let due = self
                .last_net_poll
                .is_none_or(|t| t.elapsed() >= Duration::from_millis(1));
            if net && !self.runnable.is_empty() && due {
                self.poll_net(&socks, 0)?;
            }
            self.fire_timers();
            if self.clock.is_real() {
                // R10 holds on the virtual clock only. On the real one, time passes while tasks
                // run, so waiting for an idle moment would let a busy task starve a `timeout`.
                self.fire_deadlines(false);
                self.fire_withins(false);
            } else if self.runnable.is_empty() {
                self.fire_deadlines(true);
                if self.runnable.is_empty() {
                    self.fire_withins(true);
                }
            }
            if !self.runnable.is_empty() {
                let i = self.rng.below(self.runnable.len());
                let t = self.runnable.swap_remove(i);
                self.switch_to(t)?;
                return Ok(());
            }
            let next = [self.timers.first(), self.deadlines.first()]
                .into_iter()
                .flatten()
                .map(|e| e.0)
                .chain(self.within_deadlines.first().map(|e| e.0))
                .min();
            if net {
                // Time passes for real while a task waits on the network (spec §4.2).
                // Rounded up, so the slice is never 0 ms (a spin) just before the deadline.
                let left = self.budget.remaining().as_micros().div_ceil(1000) as u64;
                let slice = next
                    .map(|at| at.saturating_sub(self.clock.now()))
                    .unwrap_or(50)
                    .min(if resolving { 5 } else { 50 })
                    .min(left);
                self.budget.poll()?;
                self.poll_net(&socks, slice)?;
                continue;
            }
            let Some(at) = next else {
                return Err(self.deadlock());
            };
            self.wait_until(at)?;
        }
    }

    /// The open sockets some task waits on, with the keys to wake (plan A18), in key order so
    /// a seed's interleaving doesn't depend on a map's order. On the way it drops stale keys
    /// (no task parked on them any more) and wakes the waiters of a socket with no descriptor.
    /// That last case is defensive: closing a socket wakes its waiters itself.
    fn sock_waits_waking_closed(&mut self) -> Vec<(RawFd, Key)> {
        if self.sock_keys.is_empty() {
            return Vec::new();
        }
        let (mut fds, mut gone) = (Vec::new(), Vec::new());
        for &key in &self.sock_keys {
            let Key::Sock(id, _) = key else { continue };
            let parked = self.waiters.get(&key).is_some_and(|ts| {
                ts.iter().any(
                    |&t| matches!(self.tasks[t as usize].state, State::Parked(w) if w.key() == key),
                )
            });
            if !parked {
                gone.push((key, false));
                continue;
            }
            match self.heap.sock(id).and_then(|s| s.socket.as_ref()) {
                Some(s) => fds.push((s.as_raw_fd(), key)),
                None => gone.push((key, true)),
            }
        }
        for (key, closed) in gone {
            if closed {
                self.wake(key);
            } else {
                self.sock_keys.remove(&key);
                self.waiters.remove(&key);
            }
        }
        fds
    }

    /// Whether a task waits on a name resolution, dropping stale entries (the task stopped
    /// waiting: it was cancelled, or a spurious wake re-ran it).
    fn resolving(&mut self) -> bool {
        let tasks = &self.tasks;
        let mut stale = Vec::new();
        self.resolve_waits.retain(|&t| {
            let live = matches!(tasks[t as usize].state, State::Parked(w) if w.key() == Key::Resolve(t))
                && tasks[t as usize].resolving.is_some();
            if !live {
                stale.push(t);
            }
            live
        });
        for t in stale {
            self.waiters.remove(&Key::Resolve(t));
        }
        !self.resolve_waits.is_empty()
    }

    /// Wakes the tasks whose resolutions have their result.
    fn wake_resolved(&mut self) {
        let waits: Vec<TaskId> = self.resolve_waits.iter().copied().collect();
        for t in waits {
            if self.tasks[t as usize]
                .resolving
                .as_mut()
                .is_some_and(|r| r.ready())
            {
                self.wake(Key::Resolve(t));
            }
        }
    }

    /// Polls `fds` for up to `ms` and wakes the ready ones, then the finished resolutions.
    /// `ms = 0` checks without waiting; with no descriptor, it sleeps.
    fn poll_net(&mut self, fds: &[(RawFd, Key)], ms: u64) -> Result<(), Fault> {
        self.last_net_poll = Some(std::time::Instant::now());
        if fds.is_empty() && self.resolve_waits.is_empty() {
            return Ok(());
        }
        let mut pfds: Vec<libc::pollfd> = fds
            .iter()
            .map(|&(fd, key)| libc::pollfd {
                fd,
                events: match key {
                    Key::Sock(_, Dir::Write) => libc::POLLOUT,
                    _ => libc::POLLIN,
                },
                revents: 0,
            })
            .collect();
        let timeout = ms.min(i32::MAX as u64) as libc::c_int;
        // SAFETY: `pfds` is a live, exclusively borrowed array of `pfds.len()` pollfds.
        let n = unsafe { libc::poll(pfds.as_mut_ptr(), pfds.len() as libc::nfds_t, timeout) };
        if n < 0 {
            let e = std::io::Error::last_os_error();
            if e.kind() == std::io::ErrorKind::Interrupted {
                return Ok(());
            }
            return Err(Fault::internal(format!("poll failed: {e}")));
        }
        for (p, &(_, key)) in pfds.iter().zip(fds) {
            if p.revents != 0 {
                self.wake(key);
            }
        }
        self.wake_resolved();
        Ok(())
    }

    /// Lets time pass until `at`: the virtual clock jumps; the real one sleeps, but not past the
    /// evaluation's deadline.
    fn wait_until(&mut self, at: u64) -> Result<(), Fault> {
        if !self.clock.is_real() {
            self.clock.jump(at);
            return Ok(());
        }
        let now = self.clock.now();
        if at > now {
            let want = Duration::from_millis(at - now);
            let left = self.budget.remaining();
            if want > left {
                self.budget.sleep(left)?;
                return Err(self.budget.timeout_fault());
            }
            self.budget.sleep(want)?;
        }
        Ok(())
    }

    /// Switches to task `t`. Drops queued while the current task ran are routed to their
    /// owners first, so another task never runs them (H29, I1).
    fn switch_to(&mut self, t: TaskId) -> Result<(), Fault> {
        self.route_drops()?;
        debug_assert!(self.heap.dropped.is_empty(), "every drop is routed");
        if t == self.cur {
            return Ok(());
        }
        let mine = std::mem::take(&mut self.frames);
        self.tasks[self.cur as usize].frames = mine;
        self.frames = std::mem::take(&mut self.tasks[t as usize].frames);
        self.cur = t;
        Ok(())
    }

    /// Every task is parked and no timer is pending (spec §5.5): one line per blocked task.
    fn deadlock(&self) -> Fault {
        let mut lines = Vec::new();
        for (i, t) in self.tasks.iter().enumerate() {
            let State::Parked(w) = t.state else { continue };
            let frames = if i as TaskId == self.cur {
                &self.frames
            } else {
                &t.frames
            };
            let who = if i == 0 {
                "the main task".to_string()
            } else {
                format!("a task spawned in `{}`", t.site)
            };
            let at = self.blame(frames).2;
            lines.push(format!("  {who} waits for {} in `{at}`", w.describe()));
        }
        let mut f = Fault::new(
            "deadlock",
            format!("every task is blocked:\n{}", lines.join("\n")),
        );
        f.def = "expr".into();
        f
    }
}
