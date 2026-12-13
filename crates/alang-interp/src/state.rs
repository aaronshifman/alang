//! A machine's state, saved and restored whole (D2b B4): what a debugger's snapshot holds.
//! Sockets are shared, never copied (B8): the heap keeps each entry's `SockMeta`, and a restore
//! is given the sockets it may use (`Socks`).

use std::collections::{BTreeSet, HashMap};
use std::time::{Duration, Instant};

use alang_lower::Program;

use crate::budget::{Budget, Config, Fault};
use crate::heap::{Heap, SavedHeap, Socks};
use crate::machine::{ContSlot, Frame, GState, Guard, HandleRec, Io, Machine, RunPhase, Watches};
use crate::sandbox::Verdict;
use crate::tasks::{Clock, Group, Key, Rng, SavedTask, TaskId, WithinId};
use crate::value::Word;

/// Every owned field of a `Machine` but its program, io and budget, with the caches left out
/// (D2b B4): the heap without sockets, the tasks, the scheduler's tables and seed, the run's
/// phase, and the budget's steps and time left. The fields mirror `Machine`'s, but for the
/// last two. `Clone` copies owned `Word`s without `inc`: clone only as part of a whole-machine
/// save (D2b B4).
#[derive(Clone)]
pub(crate) struct MachineState {
    heap: SavedHeap,
    globals: Vec<GState>,
    frames: Vec<Frame>,
    next_id: i64,
    tasks: Vec<SavedTask>,
    cur: TaskId,
    runnable: Vec<TaskId>,
    timers: BTreeSet<(u64, TaskId)>,
    deadlines: BTreeSet<(u64, TaskId)>,
    rng: Rng,
    clock: Clock,
    groups: Vec<Group>,
    waiters: HashMap<Key, Vec<TaskId>>,
    live: usize,
    net_refused: Option<(&'static str, String)>,
    fs_refused: Option<(&'static str, String, Verdict)>,
    sock_keys: BTreeSet<Key>,
    resolve_waits: BTreeSet<TaskId>,
    next_serial: u64,
    guard: Option<Guard>,
    watches: Watches,
    handles: Vec<Option<HandleRec>>,
    free_handles: Vec<u32>,
    conts: Vec<ContSlot>,
    free_conts: Vec<u32>,
    result: Option<Result<Word, Fault>>,
    withins: HashMap<WithinId, (TaskId, Option<u64>)>,
    within_deadlines: BTreeSet<(u64, WithinId)>,
    next_within: WithinId,
    phase: RunPhase,
    pending_args: Vec<Word>,
    /// The budget's steps taken and time left (`Budget::saved`).
    budget: (u64, Duration),
    /// When it was saved: a real clock restored later skips the time in between, as the
    /// budget's deadline does.
    saved_at: Instant,
}

/// A snapshot is kept by the front end and run on another thread; a rewind hands the live
/// socket table from the old run's thread to the new one's.
const _: () = {
    const fn send_clone<T: Send + Clone>() {}
    const fn send<T: Send>() {}
    send_clone::<MachineState>();
    send::<crate::heap::LiveSocks>();
};

impl MachineState {
    /// An estimate of the state's size in bytes, for the snapshot caps (D2b B6): the heap's
    /// words and objects, and the locals of every frame (running, parked, or in a
    /// continuation). The captured output is the snapshot's to add.
    pub(crate) fn estimate(&self) -> usize {
        let locals = |fs: &[Frame]| fs.iter().map(|f| f.locals.len()).sum::<usize>();
        let tasks: usize = self.tasks.iter().map(|t| locals(t.frames())).sum();
        let conts: usize = self
            .conts
            .iter()
            .map(|c| match c {
                ContSlot::Suspended { frames, .. } => locals(frames),
                ContSlot::Resumed => 0,
            })
            .sum();
        // A heap word, and a local, is 8 bytes; each object also costs its slot (count, bit,
        // the `Obj` enum and its vector's header), about 48 bytes.
        8 * self.heap.words() + 48 * self.heap.live() + 8 * (locals(&self.frames) + tasks + conts)
    }
}

impl<'p, 'io, 'b> Machine<'p, 'io, 'b> {
    /// The machine's state (D2b B4). Taken only at the top of `drive` (`before`) or at the
    /// end of a step (`after`), never inside a nested call (so `canon_depth` is 0, and a
    /// restore keeps it 0), while frames are moving, or with a watched write pending. The
    /// destructuring is exhaustive: a new field fails to build until it is saved or
    /// classified as config or cache.
    pub(crate) fn save(&self) -> MachineState {
        let Machine {
            prog: _,
            heap,
            globals,
            frames,
            budget,
            max_alloc: _,
            max_heap_words: _,
            max_depth: _,
            io: _,
            next_id,
            tasks,
            cur,
            runnable,
            timers,
            deadlines,
            rng,
            clock,
            groups,
            waiters,
            live,
            max_tasks: _,
            max_sockets: _,
            net: _,
            net_refused,
            fs: _,
            fs_refused,
            refused: _,
            logs: _,
            env_read: _,
            sock_keys,
            resolve_waits,
            resolve_delay_ms: _,
            resolvers: _,
            max_resolvers: _,
            last_net_poll: _,
            liveness: _,
            next_serial,
            guard,
            watches,
            handles,
            free_handles,
            conts,
            free_conts,
            track_moves: _,
            moves,
            result,
            canon_depth,
            withins,
            within_deadlines,
            next_within,
            phase,
            pending_args,
        } = self;
        debug_assert!(*canon_depth == 0 && moves.is_empty() && watches.pending.is_none());
        MachineState {
            heap: heap.save(),
            globals: globals.clone(),
            frames: frames.clone(),
            next_id: *next_id,
            tasks: tasks.iter().map(|t| t.save()).collect(),
            cur: *cur,
            runnable: runnable.clone(),
            timers: timers.clone(),
            deadlines: deadlines.clone(),
            rng: rng.clone(),
            clock: clock.clone(),
            groups: groups.clone(),
            waiters: waiters.clone(),
            live: *live,
            net_refused: net_refused.clone(),
            fs_refused: fs_refused.clone(),
            sock_keys: sock_keys.clone(),
            resolve_waits: resolve_waits.clone(),
            next_serial: *next_serial,
            guard: *guard,
            watches: watches.clone(),
            handles: handles.clone(),
            free_handles: free_handles.clone(),
            conts: conts.clone(),
            free_conts: free_conts.clone(),
            result: result.clone(),
            withins: withins.clone(),
            within_deadlines: within_deadlines.clone(),
            next_within: *next_within,
            phase: *phase,
            pending_args: pending_args.clone(),
            budget: budget.saved(),
            saved_at: Instant::now(),
        }
    }

    /// A machine over `prog` in state `s`, its limits, policies and caches from `config`, its
    /// sockets as `socks` gives them (D2b B4, B8); `budget` is set to the steps and time left
    /// saved. What the state saved overrides the config: the heap's `no_reuse`, the
    /// scheduler's `rng`, the `guard` and the `clock` (a real clock skipping the time since
    /// the save). `prog` may extend the program the state was saved from (D2c B8: a session's
    /// relink only appends functions and globals). It continues with `continue_shown_with`.
    pub(crate) fn restore(
        prog: &'p Program,
        io: &'io mut dyn Io,
        config: &Config,
        budget: &'b mut Budget,
        s: MachineState,
        socks: Socks,
    ) -> Machine<'p, 'io, 'b> {
        let MachineState {
            heap,
            globals,
            frames,
            next_id,
            tasks,
            cur,
            runnable,
            timers,
            deadlines,
            rng,
            mut clock,
            groups,
            waiters,
            live,
            net_refused,
            fs_refused,
            sock_keys,
            resolve_waits,
            next_serial,
            guard,
            watches,
            handles,
            free_handles,
            conts,
            free_conts,
            result,
            withins,
            within_deadlines,
            next_within,
            phase,
            pending_args,
            budget: (steps, left),
            saved_at,
        } = s;
        budget.restore(steps, left);
        clock.shift(saved_at.elapsed());
        let mut m = Machine::new(prog, io, config, budget);
        let tasks = tasks
            .into_iter()
            .map(|t| t.restore(m.resolvers.clone(), m.max_resolvers))
            .collect();
        m.heap = Heap::restore(heap, socks);
        // A program a session relinked since the save extends the saved one (D2c B8): its
        // appended globals start uninitialised.
        debug_assert!(prog.globals.len() >= globals.len());
        debug_assert!(frames.iter().all(|f| (f.fun as usize) < prog.funs.len()));
        m.globals = globals;
        m.globals.resize(prog.globals.len(), GState::Uninit);
        m.frames = frames;
        m.next_id = next_id;
        m.tasks = tasks;
        m.cur = cur;
        m.runnable = runnable;
        m.timers = timers;
        m.deadlines = deadlines;
        m.rng = rng;
        m.clock = clock;
        m.groups = groups;
        m.waiters = waiters;
        m.live = live;
        m.net_refused = net_refused;
        m.fs_refused = fs_refused;
        m.sock_keys = sock_keys;
        m.resolve_waits = resolve_waits;
        m.next_serial = next_serial;
        m.guard = guard;
        m.watches = watches;
        m.handles = handles;
        m.free_handles = free_handles;
        m.conts = conts;
        m.free_conts = free_conts;
        m.result = result;
        m.withins = withins;
        m.within_deadlines = within_deadlines;
        m.next_within = next_within;
        m.phase = phase;
        m.pending_args = pending_args;
        m
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::hook_tests::lowered;
    use crate::machine::{CapturedIo, Hook, NoHook, Shown};

    /// Saves the machine at its `n`th `before` (or, `in_after`, its `n`th `after`: where a
    /// watch or finish stop pauses, D2b B2), then stops the run: what a pause that snapshots
    /// and is never resumed leaves.
    struct SaveAt {
        n: usize,
        in_after: bool,
        seen: usize,
        saved: Option<MachineState>,
    }

    impl SaveAt {
        /// Counts a `before` or an `after`; at the `n`th of the kind asked, saves and stops.
        fn at(&mut self, m: &Machine, after: bool) -> Result<(), Fault> {
            if after != self.in_after {
                return Ok(());
            }
            self.seen += 1;
            if self.seen == self.n {
                self.saved = Some(m.save());
                return Err(Fault::new("test.saved", "saved"));
            }
            Ok(())
        }
    }

    impl Hook for SaveAt {
        const ACTIVE: bool = true;
        fn before(&mut self, m: &mut Machine) -> Result<(), Fault> {
            self.at(m, false)
        }
        fn after(&mut self, m: &mut Machine) -> Result<(), Fault> {
            self.at(m, true)
        }
        fn fault(&mut self, _: &mut Machine, _: &Fault) -> Result<(), Fault> {
            Ok(())
        }
    }

    /// Leaks checked, so a restored run that ends must have released every object.
    fn config() -> Config {
        Config {
            check_leaks: true,
            ..Config::default()
        }
    }

    /// A run's end as the tests compare it: its result and output.
    fn ended(r: Result<Shown, Fault>, out: &str) -> String {
        format!("{r:?} {out}")
    }

    /// The uninterrupted run's end, its output cut to what it printed after the `n`th
    /// `before`; and the machine saved there (`None` if the run took fewer).
    fn run_saving(prog: &Program, n: usize) -> (String, Option<MachineState>) {
        run_saving_in(prog, n, false)
    }

    /// `run_saving`, at the `n`th `after` if `in_after`.
    fn run_saving_in(prog: &Program, n: usize, in_after: bool) -> (String, Option<MachineState>) {
        let cfg = config();
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(prog, &mut io, &cfg, &mut budget);
        let whole = m.run_shown_with(&mut NoHook, &|_| Ok(Vec::new()), None);
        drop(m);
        let (mut budget, mut before) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(prog, &mut before, &cfg, &mut budget);
        let mut h = SaveAt {
            n,
            in_after,
            seen: 0,
            saved: None,
        };
        let stopped = m.run_shown_with(&mut h, &|_| Ok(Vec::new()), None);
        drop(m);
        if h.saved.is_none() {
            return (ended(whole, &io.stdout), None);
        }
        assert_eq!(stopped.unwrap_err().code, "test.saved");
        let after = io
            .stdout
            .strip_prefix(&before.stdout)
            .expect("the stopped run printed what the whole run did up to the save");
        (ended(whole, after), h.saved)
    }

    /// The machine saved at the `n`th `before` (`None` if the run took fewer).
    fn saved_at(prog: &Program, n: usize) -> Option<MachineState> {
        let cfg = config();
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(prog, &mut io, &cfg, &mut budget);
        let mut h = SaveAt {
            n,
            in_after: false,
            seen: 0,
            saved: None,
        };
        let _ = m.run_shown_with(&mut h, &|_| Ok(Vec::new()), None);
        h.saved
    }

    /// The end of the run restored from `saved` with `socks`, in a fresh machine; the heap is
    /// empty after it.
    fn continue_from(prog: &Program, saved: MachineState, socks: Socks) -> String {
        let cfg = config();
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::restore(prog, &mut io, &cfg, &mut budget, saved, socks);
        let r = m.continue_shown_with(&mut NoHook, &|_| Ok(Vec::new()), None);
        assert_eq!(m.heap.live(), 0, "every object is released: {r:?}");
        drop(m);
        ended(r, &io.stdout)
    }

    /// A machine restored from a mid-run save and continued ends as the uninterrupted run did,
    /// with every object released (D2b B2, B4).
    #[test]
    fn a_restored_machine_continues_to_the_same_end() {
        let src = "(def f (fn (n) (let ((r (ref 0))) (let ((u (ref-set! (* n 2) r))) \
                   (+ (ref-get r) 1)))))";
        let prog = lowered(src, "(+ (f 3) (f 4))");
        let mut resumed = 0;
        for n in [1, 5, 20, 40] {
            let (whole, saved) = run_saving(&prog, n);
            let Some(saved) = saved else { continue };
            assert_eq!(
                continue_from(&prog, saved, Socks::Fork),
                whole,
                "saved at before #{n}"
            );
            resumed += 1;
        }
        assert!(resumed >= 3, "the run is long enough to save in it");
    }

    /// A machine saved at the end of a step (`after`, where watch and finish stops pause)
    /// continues from the top of `drive` to the same end (D2b B2 (b)): the rest of that `after`
    /// had nothing left to do.
    #[test]
    fn a_machine_saved_after_a_step_continues_to_the_same_end() {
        let src = "(def f (fn (n) (let ((r (ref 0))) (let ((u (ref-set! (* n 2) r))) \
                   (+ (ref-get r) 1)))))";
        let prog = lowered(src, "(let ((a (f 3)) (u (println \"x\"))) (+ a (f 4)))");
        let mut resumed = 0;
        for n in [1, 4, 15, 30] {
            let (whole, saved) = run_saving_in(&prog, n, true);
            if let Some(saved) = saved {
                assert_eq!(
                    continue_from(&prog, saved, Socks::Fork),
                    whole,
                    "after #{n}"
                );
                resumed += 1;
            }
        }
        assert!(resumed >= 3, "the run is long enough to save in it");
    }

    /// A save is a copy: restoring it twice gives the same end each time (D2b A8: a snapshot
    /// is kept and rewound to any number of times).
    #[test]
    fn a_saved_state_restores_any_number_of_times() {
        let prog = lowered(
            "",
            "(let ((r (ref 1))) (let ((u (println \"x\"))) (ref-get r)))",
        );
        let (whole, saved) = run_saving(&prog, 3);
        let saved = saved.unwrap();
        assert_eq!(continue_from(&prog, saved.clone(), Socks::Fork), whole);
        assert_eq!(continue_from(&prog, saved, Socks::Fork), whole);
    }

    /// Tasks, the scheduler's queue and its seed are restored: the interleaving afterwards is
    /// the same (A12 multi-task).
    #[test]
    fn a_restored_machine_schedules_the_same() {
        let prog = lowered(
            "",
            "(scope (fn (s) (let ((a (spawn (fn () (println \"a\")) s)) \
             (b (spawn (fn () (println \"b\")) s)) (y (yield)) (c (println \"c\"))) unit)))",
        );
        let mut resumed = 0;
        for n in [1, 3, 6, 12, 20] {
            let (whole, saved) = run_saving(&prog, n);
            if let Some(saved) = saved {
                assert_eq!(
                    continue_from(&prog, saved, Socks::Fork),
                    whole,
                    "saved at #{n}"
                );
                resumed += 1;
            }
        }
        assert!(resumed >= 4, "the run is long enough to save in it");
    }

    /// A run saved while applying replay arguments continues with the rest of them (D2b B3).
    #[test]
    fn a_restored_machine_applies_the_arguments_left() {
        let prog = lowered(
            "(def len3 (fn (a b c) (+ (string-length a) (+ (string-length b) (string-length c)))))",
            "len3",
        );
        let cfg = config();
        let args = |i: &mut crate::machine::Inputs| {
            let h = i.heap();
            Ok(["a", "bb", "ccc"]
                .map(|s| h.alloc(crate::heap::Obj::Str(s.into())))
                .to_vec())
        };
        /// Saves at the first `before` while argument 1 (the second, `next: 2`) is applied.
        struct Applying(Option<MachineState>);
        impl Hook for Applying {
            const ACTIVE: bool = true;
            fn before(&mut self, m: &mut Machine) -> Result<(), Fault> {
                if self.0.is_none() && matches!(m.phase, RunPhase::Applying { next: 2, .. }) {
                    self.0 = Some(m.save());
                }
                Ok(())
            }
            fn after(&mut self, _: &mut Machine) -> Result<(), Fault> {
                Ok(())
            }
            fn fault(&mut self, _: &mut Machine, _: &Fault) -> Result<(), Fault> {
                Ok(())
            }
        }
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
        let mut h = Applying(None);
        assert_eq!(
            m.run_shown_with(&mut h, &args, None).unwrap(),
            Shown::Value("6".into())
        );
        drop(m);
        let saved = h.0.unwrap();
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::restore(&prog, &mut io, &cfg, &mut budget, saved, Socks::Fork);
        assert_eq!(m.pending_args.len(), 1);
        let r = m.continue_shown_with(&mut NoHook, &args, None);
        assert_eq!(r.unwrap(), Shown::Value("6".into()));
        assert_eq!(m.heap.live(), 0);
    }

    /// The budget's steps travel with the state: a restored run is charged from where the
    /// save was, so a step limit ends it at the same step.
    #[test]
    fn a_restored_machine_keeps_its_steps() {
        let prog = lowered(
            "(def count-down (fn (n) (if (<= n 0) 0 (count-down (- n 1)))))",
            "(count-down 100000)",
        );
        let cfg = Config {
            max_steps: 5_000,
            ..Config::default()
        };
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
        let mut h = SaveAt {
            n: 3_000,
            in_after: false,
            seen: 0,
            saved: None,
        };
        let _ = m.run_shown_with(&mut h, &|_| Ok(Vec::new()), None);
        drop(m);
        let saved = h.saved.unwrap();
        assert!(saved.budget.0 > 0);
        let steps = saved.budget.0;
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::restore(&prog, &mut io, &cfg, &mut budget, saved, Socks::Fork);
        let r = m.continue_shown_with(&mut NoHook, &|_| Ok(Vec::new()), None);
        assert_eq!(r.unwrap_err().code, "eval.budget_exceeded");
        drop(m);
        assert_eq!(budget.saved().0, 5_001, "charged on from step {steps}");
    }

    /// A lookup in progress when saved runs again after a restore (D2b B4): the task queues for
    /// a resolver slot, starts a new lookup and ends as the uninterrupted run did.
    #[test]
    fn a_name_resolution_in_progress_runs_again() {
        let prog = lowered(
            "",
            "(scope (fn (s) (let ((t (spawn (fn () (match (net-resolve \"localhost\") ((Ok _) 1) \
             ((Err _) 2))) s)) (u (spawn (fn () (sleep 30)) s))) (await t))))",
        );
        let cfg = Config {
            resolve_delay_ms: 50,
            ..config()
        };
        /// Saves at the first `before` while a task waits on a lookup.
        struct Resolving(Option<MachineState>);
        impl Hook for Resolving {
            const ACTIVE: bool = true;
            fn before(&mut self, m: &mut Machine) -> Result<(), Fault> {
                if self.0.is_none() && m.tasks.iter().any(|t| t.resolving.is_some()) {
                    self.0 = Some(m.save());
                }
                Ok(())
            }
            fn after(&mut self, _: &mut Machine) -> Result<(), Fault> {
                Ok(())
            }
            fn fault(&mut self, _: &mut Machine, _: &Fault) -> Result<(), Fault> {
                Ok(())
            }
        }
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
        let mut h = Resolving(None);
        let whole = m.run_shown_with(&mut h, &|_| Ok(Vec::new()), None);
        drop(m);
        let saved = h.0.expect("a step ran while the lookup was in progress");
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::restore(&prog, &mut io, &cfg, &mut budget, saved, Socks::Fork);
        let r = m.continue_shown_with(&mut NoHook, &|_| Ok(Vec::new()), None);
        assert_eq!(r, whole);
        assert_eq!(m.heap.live(), 0);
    }

    /// The primitive each fault happened in: the top frame's statement, as the hook sees it.
    struct FaultedIn(Vec<alang_lower::Prim>);

    impl Hook for FaultedIn {
        const ACTIVE: bool = true;
        fn before(&mut self, _: &mut Machine) -> Result<(), Fault> {
            Ok(())
        }
        fn after(&mut self, _: &mut Machine) -> Result<(), Fault> {
            Ok(())
        }
        fn fault(&mut self, m: &mut Machine, _: &Fault) -> Result<(), Fault> {
            let fr = m.frames.last().expect("a fault in a frame");
            let b = &m.prog.funs[fr.fun as usize].blocks[fr.block as usize];
            // The pc is past the statement that faulted.
            if let Some(alang_lower::Stmt::Let(_, alang_lower::Op::Prim { prim, .. })) =
                b.stmts.get(fr.pc.wrapping_sub(1))
            {
                self.0.push(*prim);
            }
            Ok(())
        }
    }

    /// Saves once the run holds `n` open sockets and no connect is in progress; with
    /// `take`, also takes the live socket table (as a rewinding session does, D2b B5) and
    /// stops the run.
    struct Sockets {
        n: usize,
        take: bool,
        saved: Option<MachineState>,
        live: Option<crate::heap::LiveSocks>,
    }

    impl Sockets {
        fn new(n: usize, take: bool) -> Sockets {
            Sockets {
                n,
                take,
                saved: None,
                live: None,
            }
        }
    }

    impl Hook for Sockets {
        const ACTIVE: bool = true;
        fn before(&mut self, m: &mut Machine) -> Result<(), Fault> {
            let connecting = m.tasks.iter().any(|t| t.connecting.is_some());
            if self.saved.is_none() && m.heap.open_socks() == self.n && !connecting {
                self.saved = Some(m.save());
                if self.take {
                    self.live = Some(m.heap.take_socks());
                    return Err(Fault::new("test.saved", "saved"));
                }
            }
            Ok(())
        }
        fn after(&mut self, _: &mut Machine) -> Result<(), Fault> {
            Ok(())
        }
        fn fault(&mut self, _: &mut Machine, _: &Fault) -> Result<(), Fault> {
            Ok(())
        }
    }

    /// Loopback only, leaks checked.
    fn net_config() -> Config {
        Config {
            net: crate::budget::NetPolicy::Loopback,
            ..config()
        }
    }

    /// A socket entry restored as a placeholder faults on every use (D2b B8), with the code
    /// its restore gave: here in `listener-addr` and in `tcp-close` (the listener is used
    /// last, so it stays open until then). Freeing it closes nothing and leaks nothing.
    #[test]
    fn a_lost_socket_faults_on_use() {
        use alang_lower::Prim;
        let connected = |body: &str| {
            format!(
                "(match (tcp-listen \"127.0.0.1\" 0) ((Ok l) (match (listener-addr l) ((Pair h p) \
                 (match (tcp-connect h p) ((Ok c) (let ((u (yield)) (r {body}) \
                 (v (listener-close l))) \"ok\")) \
                 ((Err e) (show e)))))) ((Err e) (show e)))"
            )
        };
        let cfg = net_config();
        for (body, prim) in [
            ("(listener-addr l)", Prim::ListenerAddr),
            ("(tcp-close c)", Prim::TcpClose),
        ] {
            let prog = lowered("", &connected(body));
            let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
            let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
            let mut h = Sockets::new(2, false);
            let whole = m.run_shown_with(&mut h, &|_| Ok(Vec::new()), None);
            assert_eq!(whole.unwrap(), Shown::Value("\"ok\"".into()), "{body}");
            drop(m);
            let saved = h.saved.unwrap();
            for (socks, code) in [
                (Socks::Fork, "debug.socket_in_fork"),
                (Socks::Rewind(Default::default()), "debug.socket_gone"),
            ] {
                let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
                let mut m =
                    Machine::restore(&prog, &mut io, &cfg, &mut budget, saved.clone(), socks);
                assert_eq!(m.heap.open_socks(), 0, "no socket is copied");
                let mut h = FaultedIn(Vec::new());
                let f = m
                    .continue_shown_with(&mut h, &|_| Ok(Vec::new()), None)
                    .unwrap_err();
                assert_eq!(f.code, code, "{body}: {f:?}");
                assert_eq!(h.0, [prim], "{body}");
                assert!(f.message.contains("open a new"), "{}", f.message);
                assert!(f.unwound);
                assert_eq!(
                    m.heap.live(),
                    0,
                    "the placeholders are freed with their objects"
                );
            }
        }
    }

    /// A rewind shares a socket still open (D2b B8): the restored run uses the live listener
    /// the old run made, and ends as it would have.
    #[test]
    fn a_rewind_keeps_a_live_socket() {
        let prog = lowered(
            "",
            "(match (tcp-listen \"127.0.0.1\" 0) ((Ok l) (let ((u (yield))) \
             (match (listener-addr l) ((Pair h p) (> p 0))))) ((Err e) false))",
        );
        let cfg = net_config();
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
        let mut h = Sockets::new(1, true);
        let stopped = m.run_shown_with(&mut h, &|_| Ok(Vec::new()), None);
        assert_eq!(stopped.unwrap_err().code, "test.saved");
        drop(m);
        let (saved, live) = (h.saved.unwrap(), h.live.unwrap());
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::restore(
            &prog,
            &mut io,
            &cfg,
            &mut budget,
            saved,
            Socks::Rewind(live),
        );
        assert_eq!(m.heap.open_socks(), 1, "the live listener is kept");
        let r = m.continue_shown_with(&mut NoHook, &|_| Ok(Vec::new()), None);
        assert_eq!(r.unwrap(), Shown::Value("true".into()));
        assert_eq!((m.heap.live(), m.heap.open_socks()), (0, 0));
    }

    /// A TlsConn's placeholder faults too (D2b B8): `tls_of` checks the entry like `sock_of`.
    #[test]
    fn a_lost_tls_entry_faults_on_use() {
        let prog = lowered("", "1");
        let cfg = config();
        let (mut budget, mut io) = (Budget::new(&cfg), CapturedIo::default());
        let mut m = Machine::new(&prog, &mut io, &cfg, &mut budget);
        let local = "127.0.0.1:1".parse().unwrap();
        let mut s = crate::heap::Sock::plain(None, local, Some(local));
        s.lost = Some(crate::heap::Lost::InFork);
        let id = m.heap.add_sock(s);
        let t = m.heap.alloc(crate::heap::Obj::TlsConn(id));
        assert_eq!(m.tls_of(t).unwrap_err().code, "debug.socket_in_fork");
        m.heap.dec(t).unwrap();
        assert!(
            m.heap.sock(id).is_none(),
            "freeing the placeholder is not a use"
        );
    }

    /// More live objects make a larger estimate (D2b B6).
    #[test]
    fn the_estimate_grows_with_the_heap() {
        let prog = lowered(
            "",
            "(let ((a (ref \"a\")) (b (ref \"bb\")) (c (ref \"ccc\")) (u (println \"x\"))) \
             (+ (string-length (ref-get a)) (+ (string-length (ref-get b)) \
             (string-length (ref-get c)))))",
        );
        // Every other `before`, saved only (no uninterrupted run): the three refs and their
        // strings are all live at two in a row.
        let saves: Vec<MachineState> = (1..40)
            .step_by(2)
            .filter_map(|n| saved_at(&prog, n))
            .collect();
        let fewest = saves.iter().min_by_key(|s| s.heap.live()).unwrap();
        let most = saves.iter().max_by_key(|s| s.heap.live()).unwrap();
        assert!(
            most.heap.live() >= fewest.heap.live() + 6,
            "three refs and their strings"
        );
        assert!(most.estimate() > fewest.estimate());
    }
}
