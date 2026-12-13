//! The session thread and its hook: pausing before marked instructions, serving commands.

use std::cell::RefCell;
use std::collections::{HashMap, VecDeque};
use std::rc::Rc;
use std::sync::mpsc::{Receiver, Sender};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use alang_lower::{BlockId, Fun, FunId, Lowered, Mark, Program, Var};
use alang_store::{Hash, NO_NODE, NodeId, SourceMap};
use alang_syntax::Diagnostic;

use super::evaluate::EvalRequest;
use super::inspect::resting_point;
use super::snapshot::{HookState, IoKind, IoLog, IoOp, Snapshot};
use super::watch::{WatchRequest, release_pending};
use super::{
    Args, BreakAt, BreakHit, BreakSpec, Condition, DebugError, FrameSite, LocalShapes, Location,
    Maps, Mode, Report, Resume, SetValue, Start, Stop, TaskFrames, TypeRequest, WatchInfo,
};
use crate::budget::{Budget, Config, Fault};
use crate::control::{Halt, Slot};
use crate::heap::{LiveSocks, Socks};
use crate::locate::trace_lines;
use crate::machine::{CapturedIo, Hook, Inputs, Io, Machine, Moved, Ret, Shown, truncation_marker};
use crate::structural::show_raw;
use crate::tasks::{State, TaskId};
use crate::value::Word;

/// Where the answer to one command goes.
pub(crate) type Reply<T> = Sender<Result<T, DebugError>>;

/// What consulting a breakpoint at a mark gave (`DebugHook::verdict`).
enum Verdict {
    /// Its condition is false.
    Pass,
    /// It stops, labelled.
    Hit(BreakHit),
    /// Its condition was not run, or was halted, because the interrupt is requested: the
    /// interrupt stops there.
    Interrupted,
}

/// What the worker asks of a paused session. Each command carries its own reply channel, so
/// an inspection command is one variant and one arm of `DebugHook::pause`.
pub(crate) enum Cmd {
    /// Resume; the reply is the next stop, after any requests to type a condition (B5).
    Step(Mode, Reply<Progress>),
    /// The answer to `Progress::Typing`.
    Typed(Result<Condition, Vec<Diagnostic>>),
    /// Replaces the breakpoints.
    Breaks(Vec<BreakSpec>, Reply<()>),
    /// Every live task's frames.
    Frames(Reply<Vec<TaskFrames>>),
    /// Where a frame is, for typing an expression there: task (default: the paused one), frame.
    Site(Option<u32>, usize, Reply<FrameSite>),
    /// The shapes of a frame's visible locals (D1.5), the frame given by its site.
    Shapes(FrameSite, Reply<LocalShapes>),
    /// Evaluates a probe in a frame.
    Eval(Box<EvalRequest>, Reply<String>),
    /// Evaluates a watch target in a frame and watches it (B6).
    Watch(Box<WatchRequest>, Reply<WatchInfo>),
    /// Removes a watch.
    Unwatch(u32, Reply<bool>),
    /// The watches.
    Watches(Reply<Vec<WatchInfo>>),
    /// A snapshot of the paused session (D2b B1, B4).
    Snapshot(Reply<Box<Snapshot>>),
    /// Ends the run for a rewind (D2b B5): the reply is its live socket table, which the run
    /// continuing from the snapshot keeps what it can of.
    Rewind(Reply<LiveSocks>),
    /// Ends the run for a redefinition (D2c B8): the reply is a snapshot of the paused state
    /// and the live socket table, which the run continuing on the relinked program keeps.
    /// Refused where `Snapshot` is.
    Handover(Reply<(Box<Snapshot>, LiveSocks)>),
    /// Sets locals of the paused frame at once (D2b B10): the frame, each local's name with the
    /// probe giving its new value, and what stops the probes; the reply is the values, printed.
    Set(Box<SetRequests>, Reply<Vec<String>>),
    End,
}

/// What `Cmd::Set` asks for: the paused frame, each local's name with the probe giving its new
/// value, and what stops the probes.
pub(crate) type SetRequests = (FrameSite, Vec<(String, SetValue)>, Halt);

/// What a step's reply channel carries: requests to type a condition (B5), then its stop.
pub(crate) enum Progress {
    Stopped(Box<Report>),
    /// The session waits for `Cmd::Typed`.
    Typing(TypeRequest),
}

/// The most conditions a breakpoint keeps typed at particular shapes (B4); the oldest goes.
const CONDITIONS_KEPT: usize = 16;

/// The most bytes of a value `finish` reports.
pub(super) const RETURNED_BYTES: usize = 10_000;
/// The steps showing a value (`finish`), or every local of one `frames` call, may take.
const SHOW_STEPS: u64 = 100_000;

/// The budget for showing values while paused.
pub(super) fn show_budget() -> Budget {
    Budget::new(&Config {
        max_steps: SHOW_STEPS,
        ..Config::default()
    })
}

fn ended() -> Fault {
    Fault::new("debug.ended", "the session ended")
}

/// The session's IO: captured, and readable by the hook while the machine holds it; the
/// console output and input, and the file and network builtins' notes, go into the session's
/// io log (D2b B7).
struct SharedIo {
    out: Rc<RefCell<CapturedIo>>,
    log: Arc<Mutex<IoLog>>,
}

impl SharedIo {
    /// Logs `op`.
    fn log(&self, op: IoOp) {
        self.log
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(op);
    }

    /// Logs the console operation `op`.
    fn console(&self, op: &'static str, write: bool) {
        self.log(IoOp {
            kind: IoKind::Console,
            op,
            target: None,
            write,
            count: 1,
        });
    }
}

impl Io for SharedIo {
    fn print(&mut self, s: &str) {
        self.out.borrow_mut().print(s);
        self.console("print", true);
    }
    fn eprint(&mut self, s: &str) {
        self.out.borrow_mut().eprint(s);
        self.console("eprint", true);
    }
    fn read_line(&mut self) -> Result<Option<String>, String> {
        let line = self.out.borrow_mut().read_line();
        self.console("read-line", false);
        line
    }
    fn args(&self) -> Vec<String> {
        self.out.borrow().args()
    }
    fn logs(&self) -> bool {
        true
    }
    fn note(&mut self, op: IoOp) {
        self.log(op);
    }
}

/// The session thread: runs the program under a `DebugHook`, answering `first` with the first
/// stop, then reports how the run ended. Its io goes into `s.log`.
pub(crate) fn run(s: Start, cmds: Receiver<Cmd>, first: Reply<Progress>) {
    let Start {
        prog,
        maps,
        config,
        args,
        hold,
        idle,
        slots,
        interrupt,
        breaks,
        log,
    } = s;
    let out = Rc::new(RefCell::new(CapturedIo::with_limit(config.max_stdout)));
    let mut io = SharedIo {
        out: out.clone(),
        log,
    };
    let mut budget = Budget::new(&config);
    let resume = Resume {
        config: config.clone(),
        interrupt,
        slots,
        idle,
        breaks,
    };
    let mut hook = DebugHook::new(prog.clone(), maps, resume, out, cmds, first);
    // Without arguments there is nothing to hold for.
    hook.holding = hold && args.is_some();
    hook.inputs = args.clone();
    let mut m = Machine::new(&prog, &mut io, &config, &mut budget);
    // The run's value is shown as eval shows it, through canonical functions, before the
    // globals are released (L1 A7); paused frames' values stay raw (Q2).
    let r = m.run_shown_with(&mut hook, &|h| applied(&args, h), None);
    finish(&mut hook, &mut m, r);
}

/// A session thread continuing from `snap` with `socks` (D2b B5) and the session's `r`,
/// running `prog` located with `maps`: the session's edits' (D2c B10), which extend the
/// program the snapshot was taken in. Its breakpoints are `r`'s, keeping what the snapshot
/// consulted, and the conditions it typed when `prog` is the snapshot's own (B9: a condition
/// is an extension of the program it was typed for). Reports the snapshot's stop (with no
/// output: what it reported is restored), then runs as `run` does, from the top of `drive`.
/// Its io goes into `log`, the session's.
#[allow(clippy::too_many_arguments)]
pub(crate) fn resume(
    snap: Snapshot,
    prog: Arc<Program>,
    maps: Arc<Maps>,
    socks: Socks,
    r: Resume,
    log: Arc<Mutex<IoLog>>,
    cmds: Receiver<Cmd>,
    first: Reply<Progress>,
) {
    let Snapshot {
        prog: taken_in,
        machine,
        hook: mut state,
        out,
        stop,
        hit,
        ..
    } = snap;
    // Its function ids may collide with functions a relink appended.
    if !Arc::ptr_eq(&taken_in, &prog) {
        state.breaks.conds.clear();
    }
    let config = r.config.clone();
    let out = Rc::new(RefCell::new(out));
    let mut io = SharedIo {
        out: out.clone(),
        log,
    };
    let mut budget = Budget::new(&config);
    let mut hook = DebugHook::new(prog.clone(), maps, r, out, cmds, first);
    hook.restore(state);
    // Labelled as the step that made it was, while the session still has that breakpoint.
    hook.hit = hit.filter(|h| hook.breaks.specs.iter().any(|s| s.id == h.id));
    let mut m = Machine::restore(&prog, &mut io, &config, &mut budget, machine, socks);
    if hook.pause(&mut m, stop, false).is_err() {
        // Ended (or rewound) at the snapshot's stop.
        return;
    }
    let args = hook.inputs.clone();
    let r = m.continue_shown_with(&mut hook, &|h| applied(&args, h), None);
    finish(&mut hook, &mut m, r);
}

/// The replay arguments `args` builds (none without a builder).
fn applied(args: &Option<Args>, h: &mut Inputs) -> Result<Vec<Word>, Fault> {
    match args {
        Some(a) => a(h),
        None => Ok(Vec::new()),
    }
}

/// The end of a session thread's run `r`: releases the watches, checks the heap and sends
/// the final report (nothing when the session was ended or rewound).
fn finish(hook: &mut DebugHook, m: &mut Machine, r: Result<Shown, Fault>) {
    // The watched objects are the session's, not the program's: released before the heap is
    // checked. Like the globals, only once the run has ended.
    let r = match r {
        Ok(shown) => hook.release_watches(m).map(|()| shown),
        Err(f) => Err(f),
    };
    let stop = match r {
        // As `eval` checks (`Config::check_leaks`): the run released everything.
        Ok(Shown::Value(_)) if hook.config.check_leaks && m.heap.live() != 0 => Stop::Fault {
            code: "internal".into(),
            message: format!("{} objects are still alive after evaluation", m.heap.live()),
            location: None,
            backtrace: Vec::new(),
            last: true,
        },
        Ok(Shown::Value(s)) => Stop::Value(s),
        Ok(Shown::Exited(n)) => Stop::Exited(n),
        // Ended by the worker (or idle), or rewound.
        Err(f) if f.code == "debug.ended" => return,
        // A fault the hook saw as resumable can still end the run: a child's fault installed
        // in an owner unwinding out of its scope reaches the root without being raised again.
        Err(f) => hook.fault_stop(m, &f, true),
    };
    // The thread exits after this report.
    let report = Report {
        last: true,
        notes: m.notes(),
        ..hook.report(stop)
    };
    // The slot is free before the reply arrives: a finished run holds none.
    drop(hook.slot.take());
    if let Some(r) = hook.reply.take() {
        let _ = r.send(Ok(Progress::Stopped(Box::new(report))));
    }
}

/// Where a frame is: the node it is at, and whether the statement before its pc has finished
/// (stopped between statements) or is still running (paused inside it: a call, or a fault).
#[derive(Clone, Copy)]
pub(super) struct Point {
    pub(super) node: NodeId,
    pub(super) finished: bool,
}

pub(crate) struct DebugHook {
    /// The run's limits; `debug_eval`'s sub-runs get the same.
    pub(super) config: Config,
    /// The program the machine runs: what a condition is lowered as an extension of.
    prog: Arc<Program>,
    pub(super) maps: Arc<Maps>,
    /// Per function, block and mark: whether a step can stop there (`stoppable`).
    stoppable: Vec<Vec<Vec<bool>>>,
    cmds: Receiver<Cmd>,
    /// Where the next stop goes: the reply of the step command that resumed the run.
    reply: Option<Reply<Progress>>,
    idle: Duration,
    pub(super) mode: Mode,
    /// Where the current step started: task, frame count, top frame serial.
    from: (TaskId, usize, u64),
    /// `finish`: the caller's variable the finishing frame returns into, if it returns into one.
    finish_into: Option<Var>,
    /// `finish`: the finishing frame is in a suspended continuation (H32), so the depth of the
    /// task's frames says nothing about it until it is attached again.
    finish_parked: bool,
    /// `finish` ended without a value: the next stop reports `Returned`.
    pub(super) pending_return: bool,
    breaks: Breaks,
    /// The breakpoint the stop being made hit, for its report.
    hit: Option<BreakHit>,
    /// Where the paused task's top frame is.
    pub(super) top: Point,
    /// Per task: the frame serial, block, pc and the last mark index already passed there.
    /// A parked `Retry` (await, sleep, send, recv, a global another task computes) rewinds the
    /// pc, so `before` sees the same instruction again; its marks must not stop twice. (Jumps
    /// only go forward to join blocks, so nothing else revisits a pc in one frame.) Recorded
    /// only at pcs with a mark a step could stop at (a body mark or a stop) or a breakpoint
    /// hit: since every expression is marked, nearly every pc has marks, and the others need no
    /// record. The edge this leaves is benign: a breakpoint set while a task is parked on a
    /// `Retry` at a pc with neither can stop when the task comes back to that pc, as it would
    /// have the first time.
    passed: HashMap<TaskId, (u64, BlockId, usize, usize)>,
    /// Pause until the last argument is applied (replay).
    holding: bool,
    out: Rc<RefCell<CapturedIo>>,
    /// Output already reported.
    reported: Reported,
    /// The eval pool slot the run holds (C5 plan, A7): given back while paused.
    slot: Option<Slot>,
    /// Requested from outside: pause at the next stop, whatever the mode.
    pub(super) interrupt: Halt,
    /// The next report is of a stop the interrupt made.
    pub(super) interrupted: bool,
    /// The last watch id handed out (B6); the watches themselves are `Machine::watches`.
    pub(super) next_watch: u32,
    /// Each watch's label, by id.
    pub(super) watch_labels: HashMap<u32, String>,
    /// The replay's argument builder (`Start::args`): a snapshot keeps it, so a run resumed
    /// before the arguments are built builds them again (D2b B3).
    inputs: Option<Args>,
    /// The stop the session is paused at, or last paused at (a snapshot's stop).
    last_stop: Option<Stop>,
    /// The breakpoint that made `last_stop` (its report's `breakpoint`).
    last_hit: Option<BreakHit>,
}

/// How much of the captured output a report has covered.
#[derive(Clone, Copy, Default)]
pub(super) struct Reported {
    /// Lengths of the captured stdout and stderr.
    stdout: usize,
    stderr: usize,
    /// Bytes of each dropped past `max_stdout`.
    stdout_dropped: usize,
    stderr_dropped: usize,
}

/// Where a task is: its top frame's serial, block and pc.
type Pc = (u64, BlockId, usize);

/// The breakpoints (B1–B3), indexed by the functions they can stop in. Plain data, so a
/// snapshot can copy it (B10).
#[derive(Default, Clone)]
pub(super) struct Breaks {
    specs: Vec<BreakSpec>,
    /// Per function (by `FunId`), the breakpoints (indices into `specs`) that can stop in it;
    /// empty for most.
    by_fun: Vec<Vec<usize>>,
    /// Per task, the pc (frame serial, block, pc) breakpoints were last consulted at, and
    /// which: the other marks of their paths at that pc pass (B2), and a condition is
    /// evaluated once there.
    last: HashMap<TaskId, (Pc, Vec<u32>)>,
    /// Per breakpoint id, its conditions typed so far (B4).
    conds: HashMap<u32, Conditions>,
}

/// A breakpoint's typed conditions: one typed for every instance, or up to `CONDITIONS_KEPT`
/// each typed at the locals' shapes of a hit (oldest first).
#[derive(Clone, Default)]
struct Conditions {
    every: Option<Condition>,
    at: VecDeque<(LocalShapes, Condition)>,
}

/// What a breakpoint's condition is typed from: kept across `set_breaks` while these agree.
fn typed_from(s: &BreakSpec) -> (&(Hash, u32), NodeId, &Option<String>) {
    (&s.member, s.node, &s.when)
}

impl Breaks {
    /// `specs`, indexed for `prog`: a node breakpoint can stop in every function whose origin is
    /// its member (its closures too); an entry breakpoint in its member's own function or
    /// initializer (D1). A member the program does not lower has no functions in it (every
    /// origin is a lowered member), so its breakpoints never hit. What was consulted where
    /// (`last`) carries over from `old`, the breakpoints these replace, so a stop's other marks
    /// still pass after a `set_breaks` while paused there; so do the typed conditions of each
    /// breakpoint whose id, member, node and condition are unchanged.
    fn new(prog: &Program, specs: Vec<BreakSpec>, old: Breaks) -> Breaks {
        let mut by_fun: Vec<Vec<usize>> = vec![Vec::new(); prog.funs.len()];
        for (i, spec) in specs.iter().enumerate() {
            let own = match prog.members.get(&spec.member) {
                Some(Lowered::Fun { id, .. }) => Some(*id),
                Some(Lowered::Caf(g)) => Some(prog.globals[*g as usize].init),
                None => None,
            };
            match (&spec.at, own) {
                // A replay's first stop is its property's or law's entry, made by
                // `Session::start`'s step, so an entry breakpoint there does not label it (B3).
                (BreakAt::Entry, Some(f)) => by_fun[f as usize].push(i),
                (BreakAt::Entry, None) => {}
                (BreakAt::Nodes(_), _) => {
                    for (f, fun) in prog.funs.iter().enumerate() {
                        if fun.origin == Some(spec.member) {
                            by_fun[f].push(i);
                        }
                    }
                }
            }
        }
        let Breaks {
            specs: old_specs,
            last,
            conds: mut old_conds,
            ..
        } = old;
        let conds = specs
            .iter()
            .filter(|s| {
                old_specs
                    .iter()
                    .any(|o| o.id == s.id && typed_from(o) == typed_from(s))
            })
            .filter_map(|s| Some((s.id, old_conds.remove(&s.id)?)))
            .collect();
        Breaks {
            specs,
            by_fun,
            last,
            conds,
        }
    }

    /// Breakpoint `id`'s condition typed for every instance, or else at `shapes` (`None`:
    /// only one typed for every instance is wanted).
    fn condition(&self, id: u32, shapes: Option<&LocalShapes>) -> Option<&Condition> {
        let c = self.conds.get(&id)?;
        c.every.as_ref().or_else(|| {
            let shapes = shapes?;
            c.at.iter().find(|(s, _)| s == shapes).map(|(_, c)| c)
        })
    }

    /// Keeps `c`, breakpoint `id`'s condition typed at `shapes`.
    fn keep(&mut self, id: u32, shapes: LocalShapes, c: Condition) {
        let kept = self.conds.entry(id).or_default();
        if c.every_instance {
            kept.every = Some(c);
            kept.at.clear();
        } else {
            if kept.at.len() >= CONDITIONS_KEPT {
                kept.at.pop_front();
            }
            kept.at.push_back((shapes, c));
        }
    }

    /// The breakpoints (indices into `specs`) that can stop in function `fun`.
    fn in_fun(&self, fun: FunId) -> &[usize] {
        self.by_fun.get(fun as usize).map_or(&[], Vec::as_slice)
    }

    /// The breakpoints (indices into `specs`, in order) that mark `mark` of function `fun`
    /// names, leaving out those already consulted in task `t` at `at` (frame serial, block, pc).
    fn matching(&self, fun: FunId, mark: &Mark, t: TaskId, at: Pc) -> Vec<usize> {
        let mut found: Vec<usize> = self
            .in_fun(fun)
            .iter()
            .copied()
            .filter(|&i| match &self.specs[i].at {
                // Only in its member's own function: its body mark, whatever node that names.
                BreakAt::Entry => mark.body,
                BreakAt::Nodes(ns) => ns.contains(&mark.node),
            })
            .collect();
        if !found.is_empty()
            && let Some((p, ids)) = self.last.get(&t)
            && *p == at
        {
            found.retain(|i| !ids.contains(&self.specs[*i].id));
        }
        found
    }

    /// Records that breakpoint `id` was consulted in task `t` at `at`.
    fn consulted(&mut self, t: TaskId, at: Pc, id: u32) {
        match self.last.get_mut(&t) {
            Some((p, ids)) if *p == at => ids.push(id),
            _ => {
                self.last.insert(t, (at, vec![id]));
            }
        }
    }
}

/// Per function and block, per mark: whether a step can stop there (a body mark, or a node
/// `SourceMap::is_stop` says is one). Read once per session, so `before` only indexes it.
fn stoppable(prog: &Program, maps: &Maps) -> Vec<Vec<Vec<bool>>> {
    prog.funs
        .iter()
        .map(|fun| {
            let map = maps.of(fun);
            fun.blocks
                .iter()
                .map(|b| {
                    b.marks
                        .iter()
                        .map(|k| {
                            k.body
                                || map.is_some_and(|map| {
                                    (k.node as usize) < map.len() && map.is_stop(k.node)
                                })
                        })
                        .collect()
                })
                .collect()
        })
        .collect()
}

impl DebugHook {
    /// A hook for a run of `prog` with the session's `r`, capturing into `out`, taking
    /// commands from `cmds` and sending its first stop to `first`: about to run its first
    /// step. It holds an eval slot (if `r` has a pool gate) until it pauses.
    fn new(
        prog: Arc<Program>,
        maps: Arc<Maps>,
        r: Resume,
        out: Rc<RefCell<CapturedIo>>,
        cmds: Receiver<Cmd>,
        first: Reply<Progress>,
    ) -> DebugHook {
        let Resume {
            config,
            interrupt,
            slots,
            idle,
            breaks,
        } = r;
        // Held while the machine runs; `pause` gives it back while waiting for a command.
        let slot = slots.map(|s| {
            s.acquire(&Halt::new())
                .expect("an unrequested halt never refuses")
        });
        DebugHook {
            config,
            stoppable: stoppable(&prog, &maps),
            breaks: Breaks::new(&prog, breaks, Breaks::default()),
            prog,
            maps,
            cmds,
            reply: Some(first),
            idle,
            mode: Mode::Step,
            from: (0, 0, 0),
            finish_into: None,
            finish_parked: false,
            pending_return: false,
            hit: None,
            top: Point {
                node: NO_NODE,
                finished: true,
            },
            passed: HashMap::new(),
            holding: false,
            out,
            reported: Reported::default(),
            slot,
            interrupt,
            interrupted: false,
            next_watch: 0,
            watch_labels: HashMap::new(),
            inputs: None,
            last_stop: None,
            last_hit: None,
        }
    }

    /// What the hook holds between stops (D2b B4), for a snapshot. Taken while paused, so
    /// what a stop's report takes (`hit`, `interrupted`) is already gone. The destructuring is
    /// exhaustive: a new field fails to build until it is saved or classified.
    fn state(&self) -> HookState {
        let DebugHook {
            config: _,
            prog: _,
            maps: _,
            stoppable: _,
            cmds: _,
            reply: _,
            idle: _,
            mode,
            from,
            finish_into,
            finish_parked,
            pending_return,
            breaks,
            hit: _,
            top,
            passed,
            holding,
            out: _,
            reported,
            slot: _,
            interrupt: _,
            interrupted: _,
            next_watch,
            watch_labels,
            inputs,
            last_stop: _,
            last_hit: _,
        } = self;
        HookState {
            mode: *mode,
            from: *from,
            finish_into: *finish_into,
            finish_parked: *finish_parked,
            pending_return: *pending_return,
            breaks: Breaks {
                by_fun: Vec::new(),
                ..breaks.clone()
            },
            top: *top,
            passed: passed.clone(),
            holding: *holding,
            inputs: inputs.clone(),
            reported: *reported,
            next_watch: *next_watch,
            watch_labels: watch_labels.clone(),
        }
    }

    /// Takes up a snapshot's hook state `s` (D2b B4): the breakpoints stay the session's
    /// current ones, with what `s` consulted and the conditions it typed for those unchanged.
    fn restore(&mut self, s: HookState) {
        let HookState {
            mode,
            from,
            finish_into,
            finish_parked,
            pending_return,
            breaks,
            top,
            passed,
            holding,
            inputs,
            reported,
            next_watch,
            watch_labels,
        } = s;
        let specs = std::mem::take(&mut self.breaks).specs;
        self.breaks = Breaks::new(&self.prog, specs, breaks);
        self.mode = mode;
        self.from = from;
        self.finish_into = finish_into;
        self.finish_parked = finish_parked;
        self.pending_return = pending_return;
        self.top = top;
        self.passed = passed;
        self.holding = holding;
        self.inputs = inputs;
        self.reported = reported;
        self.next_watch = next_watch;
        self.watch_labels = watch_labels;
    }

    /// A snapshot of the session paused in `m` (D2b B1): refused at a fault stop (`last`, or
    /// a task's fault about to unwind), which only a replayed unwind could resume.
    fn snapshot(&self, m: &Machine, last: bool) -> Result<Box<Snapshot>, DebugError> {
        let stop = match &self.last_stop {
            Some(s @ (Stop::Paused(_) | Stop::Returned { .. } | Stop::Watched { .. })) if !last => {
                s.clone()
            }
            _ => {
                return Err(DebugError::Diagnostics(vec![
                    Diagnostic::new(
                        "debug.snapshot_here",
                        "a fault stop can't be snapshotted: the run is about to unwind",
                    )
                    .hint(
                        "take snapshots at a pause before the fault (a breakpoint or a step), \
                         or rewind to an earlier one",
                    ),
                ]));
            }
        };
        Ok(Box::new(Snapshot::new(
            self.prog.clone(),
            self.maps.clone(),
            m,
            self.state(),
            self.out.borrow().clone(),
            stop,
            self.last_hit.clone(),
        )))
    }

    /// `stop` with the output written since the last report. Output past `max_stdout` (for the
    /// whole session) is dropped; a report that dropped some ends with `eval`'s marker,
    /// counting the bytes dropped since the last report.
    fn report(&mut self, stop: Stop) -> Report {
        let out = self.out.borrow();
        let was = self.reported;
        let now = Reported {
            stdout: out.stdout.len(),
            stderr: out.stderr.len(),
            stdout_dropped: out.dropped_stdout(),
            stderr_dropped: out.dropped_stderr(),
        };
        self.reported = now;
        let text = |s: &str, from: usize, dropped: usize| {
            let mut t = s[from..].to_string();
            if dropped > 0 {
                t.push_str(&truncation_marker(dropped));
            }
            t
        };
        Report {
            stop,
            stdout: text(
                &out.stdout,
                was.stdout,
                now.stdout_dropped - was.stdout_dropped,
            ),
            stderr: text(
                &out.stderr,
                was.stderr,
                now.stderr_dropped - was.stderr_dropped,
            ),
            last: false,
            interrupted: std::mem::take(&mut self.interrupted),
            notes: Vec::new(),
            breakpoint: self.hit.take(),
        }
    }

    /// Reports `stop` and serves commands until one resumes the run. `last`: the run cannot
    /// resume; only inspection and `End` are served.
    pub(super) fn pause(&mut self, m: &mut Machine, stop: Stop, last: bool) -> Result<(), Fault> {
        self.last_stop = Some(stop.clone());
        let mut report = self.report(stop);
        self.last_hit = report.breakpoint.clone();
        if last {
            // The run's end: its notes come with it, as with a final report (`run`).
            report.notes = m.notes();
        }
        let reply = self.reply.take().ok_or_else(ended)?;
        // A paused session holds no slot (C5 plan, A7), already when its report arrives.
        if let Some(s) = &mut self.slot {
            s.suspend();
        }
        reply
            .send(Ok(Progress::Stopped(Box::new(report))))
            .map_err(|_| ended())?;
        let mut since = Instant::now();
        loop {
            let cmd = self.cmds.recv_timeout(self.idle);
            // Before each command: an eval's sub-run copies the budget, so its deadline must
            // already exclude the pause. A command's own time is taken off before the next.
            not_running(m, &mut since);
            match cmd {
                Ok(Cmd::Step(_, reply)) if last => {
                    let _ = reply.send(Err(DebugError::Ended));
                }
                Ok(Cmd::Step(mode, reply)) => {
                    // Running again: wait in line for a slot. The wait is not running time.
                    if let Some(s) = &mut self.slot {
                        s.resume();
                        not_running(m, &mut since);
                    }
                    self.reply = Some(reply);
                    self.resume(m, mode);
                    return Ok(());
                }
                Ok(Cmd::Breaks(specs, reply)) => {
                    let mut old = std::mem::take(&mut self.breaks);
                    // A finished task never comes back to a pc: its entry can go.
                    old.last
                        .retain(|t, _| !matches!(m.tasks[*t as usize].state, State::Done));
                    self.breaks = Breaks::new(m.prog, specs, old);
                    let _ = reply.send(Ok(()));
                }
                Ok(Cmd::Frames(reply)) => {
                    let _ = reply.send(Ok(self.frames(m)));
                }
                // Nothing asked for it: only `typing` waits for one.
                Ok(Cmd::Typed(_)) => {}
                Ok(Cmd::Site(task, frame, reply)) => {
                    let _ = reply.send(self.site(m, task, frame));
                }
                Ok(Cmd::Shapes(site, reply)) => {
                    let _ = reply.send(self.shapes(m, site));
                }
                Ok(Cmd::Eval(req, reply)) => {
                    // The sub-run holds a slot while it runs; a halted one waits for none.
                    if let Some(s) = &mut self.slot
                        && !s.resume_or(&req.halt)
                    {
                        let _ = reply.send(Err(DebugError::Diagnostics(vec![Diagnostic::new(
                            "eval.cancelled",
                            "evaluation was cancelled before it started",
                        )])));
                        continue;
                    }
                    let r = self.eval(m, *req);
                    if let Some(s) = &mut self.slot {
                        s.suspend();
                    }
                    let _ = reply.send(r);
                }
                // A run that cannot resume writes nothing more.
                Ok(Cmd::Watch(_, reply)) if last => {
                    let _ = reply.send(Err(DebugError::Ended));
                }
                Ok(Cmd::Watch(req, reply)) => {
                    // As `Eval`: the target's sub-run holds a slot while it runs.
                    if let Some(s) = &mut self.slot
                        && !s.resume_or(&req.halt)
                    {
                        let _ = reply.send(Err(DebugError::Diagnostics(vec![Diagnostic::new(
                            "eval.cancelled",
                            "evaluation was cancelled before it started",
                        )])));
                        continue;
                    }
                    let r = self.watch(m, *req);
                    if let Some(s) = &mut self.slot {
                        s.suspend();
                    }
                    let _ = reply.send(r);
                }
                // A run that cannot resume has no use for a new value.
                Ok(Cmd::Set(_, reply)) if last => {
                    let _ = reply.send(Err(DebugError::Ended));
                }
                Ok(Cmd::Set(req, reply)) => {
                    let (site, sets, halt) = *req;
                    // As `Eval`: the probe's sub-run holds a slot while it runs; a halted one
                    // waits for none.
                    if let Some(s) = &mut self.slot
                        && !s.resume_or(&halt)
                    {
                        let _ = reply.send(Err(DebugError::Diagnostics(vec![Diagnostic::new(
                            "eval.cancelled",
                            "evaluation was cancelled before it started",
                        )])));
                        continue;
                    }
                    let r = self.set_all(m, site, &sets, halt);
                    if let Some(s) = &mut self.slot {
                        s.suspend();
                    }
                    let _ = reply.send(r);
                }
                Ok(Cmd::Unwatch(id, reply)) => {
                    let _ = reply.send(self.unwatch(m, id));
                }
                Ok(Cmd::Watches(reply)) => {
                    let _ = reply.send(Ok(self.watches(m)));
                }
                Ok(Cmd::Snapshot(reply)) => {
                    let _ = reply.send(self.snapshot(m, last));
                }
                // A final fault's pause too (B5: the session is inspect-only there, its thread
                // still paused). The heap keeps empty entries, so the objects released as the
                // run ends close no socket.
                Ok(Cmd::Rewind(reply)) => {
                    let _ = reply.send(Ok(m.heap.take_socks()));
                    return Err(ended());
                }
                // As `Snapshot`, then as `Rewind`: the run continues on another thread.
                Ok(Cmd::Handover(reply)) => match self.snapshot(m, last) {
                    Ok(snap) => {
                        let _ = reply.send(Ok((snap, m.heap.take_socks())));
                        return Err(ended());
                    }
                    Err(e) => {
                        let _ = reply.send(Err(e));
                    }
                },
                Ok(Cmd::End) | Err(_) => return Err(ended()),
            }
        }
    }

    /// Starts a step in `mode` from where `m` is now.
    fn resume(&mut self, m: &Machine, mode: Mode) {
        self.mode = mode;
        self.pending_return = false;
        self.finish_parked = false;
        let top = m.frames.last();
        self.from = (m.cur, m.frames.len(), top.map_or(0, |f| f.serial));
        self.finish_into = top.and_then(|f| returns_into(m, f.ret));
    }

    /// Where `fun`'s frame in the current task is when it is at `node` (`NO_NODE`: somewhere
    /// unknown).
    pub(super) fn location(&self, m: &Machine, fun: &Fun, node: NodeId) -> Location {
        let map = self
            .maps
            .of(fun)
            .filter(|map| node != NO_NODE && (node as usize) < map.len());
        let name = map.map_or_else(|| self.maps.fun_name(fun), |s| s.name().to_string());
        let mut loc = at(m.cur, task_site(m), map, node, name);
        if map.is_none()
            && (fun.origin.is_some() || fun.def == "expr")
            && let Some(why) = self.maps.failure(fun.origin)
        {
            loc.text = Some(format!("(no source map: {why})"));
        }
        loc
    }

    /// `f` as a stop: its innermost site's location and its backtrace.
    fn fault_stop(&self, m: &Machine, f: &Fault, last: bool) -> Stop {
        let backtrace = trace_lines(f, |_, site| {
            match self.maps.with_node(site.member, site.node) {
                Some(map) => map.location(site.node),
                None => match self.maps.failure(site.member) {
                    Some(why) => {
                        format!("in {} (no source map: {why})", self.maps.name(site.member))
                    }
                    None => format!("in {}", self.maps.name(site.member)),
                },
            }
        });
        // A fault re-raised from another task (await, a scope's close) keeps that task's id.
        let (task, spawned_in) = match f.task_id {
            Some(t) => (t, f.task.clone()),
            None => (m.cur, task_site(m)),
        };
        let location = f.trace.first().map(|site| {
            let map = self.maps.with_node(site.member, site.node);
            let name = map.map_or_else(|| self.maps.name(site.member), |s| s.name().to_string());
            at(task, spawned_in.clone(), map, site.node, name)
        });
        Stop::Fault {
            code: f.code.into(),
            message: f.message.clone(),
            location,
            backtrace,
            last,
        }
    }

    /// The paused stop at `location`: `Returned` when a `finish` is still to be reported.
    fn stop_at(&mut self, location: Location) -> Stop {
        if std::mem::take(&mut self.pending_return) {
            Stop::Returned {
                value: None,
                location,
            }
        } else {
            Stop::Paused(location)
        }
    }

    /// Whether breakpoint `specs[i]`, whose mark the current task's top frame is at (`top`),
    /// stops: without a condition it does; with one, when the condition is true, or with the
    /// error when it fails to type or faults (B4). A condition is not run while the interrupt
    /// is requested, and one the interrupt halts is no error: the interrupt stops there
    /// instead (`Verdict::Interrupted`). `Err` only when the session ends while the condition
    /// is being typed.
    fn verdict(&mut self, m: &mut Machine, i: usize) -> Result<Verdict, Fault> {
        let spec = &self.breaks.specs[i];
        let id = spec.id;
        if spec.when.is_none() {
            return Ok(Verdict::Hit(BreakHit { id, error: None }));
        }
        if self.interrupt.is_requested() {
            return Ok(Verdict::Interrupted);
        }
        let stop = |error| {
            Ok(Verdict::Hit(BreakHit {
                id,
                error: Some(error),
            }))
        };
        let site = match self.site(m, Some(m.cur), 0) {
            Ok(site) => site,
            Err(e) => return stop(diagnostics(e)),
        };
        // Typed for every instance, or else at the paused locals' shapes.
        let shapes = match self.breaks.condition(id, None) {
            Some(_) => None,
            None => match self.shapes(m, site) {
                Ok(shapes) => Some(shapes),
                Err(e) => return stop(diagnostics(e)),
            },
        };
        if self.breaks.condition(id, shapes.as_ref()).is_none() {
            let spec = &self.breaks.specs[i];
            let shapes = shapes
                .clone()
                .expect("no condition for every instance, so the shapes were read");
            let req = TypeRequest {
                id,
                member: spec.member,
                node: spec.node,
                when: spec.when.clone().expect("a conditional breakpoint"),
                shapes: shapes.clone(),
                prog: self.prog.clone(),
            };
            match self.typing(m, req)? {
                Ok(c) => self.breaks.keep(id, shapes, c),
                // Not kept: the next hit asks again.
                Err(ds) => return stop(ds),
            }
            // Requested while the front end typed it.
            if self.interrupt.is_requested() {
                return Ok(Verdict::Interrupted);
            }
        }
        let c = self
            .breaks
            .condition(id, shapes.as_ref())
            .expect("the condition was just kept");
        // Like a pause, the condition's run is not the program's running time; its steps are
        // its own (the session's limits afresh). The interrupt halts it, but only the stop
        // takes the interrupt (`Start::interrupt`).
        let mut since = Instant::now();
        let r = self.run_probe(m, site, &c.ext, &c.scope, self.interrupt.clone());
        not_running(m, &mut since);
        match r {
            // `compile_condition` checked that the condition is a Bool.
            Ok(v) if v == "true" => Ok(Verdict::Hit(BreakHit { id, error: None })),
            Ok(v) if v == "false" => Ok(Verdict::Pass),
            Ok(v) => stop(vec![Diagnostic::new(
                "internal",
                format!("the condition gave `{v}`, not a Bool"),
            )]),
            Err(DebugError::Diagnostics(ds))
                if ds.first().is_some_and(|d| d.code == "eval.cancelled")
                    && self.interrupt.is_requested() =>
            {
                Ok(Verdict::Interrupted)
            }
            Err(e) => stop(diagnostics(e)),
        }
    }

    /// Asks the front end to type a condition (B5): sends `req` on the step's reply channel and
    /// waits for `Cmd::Typed`, as a pause waits: the eval slot is given back and the wait is
    /// not running time. Other commands cannot come (the front end is in `step_with`); one that
    /// does is refused. `Err` when the session ends meanwhile, as it does when the typer takes
    /// longer than `idle` (the wait for a command).
    fn typing(
        &mut self,
        m: &mut Machine,
        req: TypeRequest,
    ) -> Result<Result<Condition, Vec<Diagnostic>>, Fault> {
        let reply = self.reply.as_ref().ok_or_else(ended)?;
        if let Some(s) = &mut self.slot {
            s.suspend();
        }
        reply.send(Ok(Progress::Typing(req))).map_err(|_| ended())?;
        let mut since = Instant::now();
        let typed = loop {
            let cmd = self.cmds.recv_timeout(self.idle);
            not_running(m, &mut since);
            match cmd {
                Ok(Cmd::Typed(r)) => break r,
                Ok(Cmd::End) | Err(_) => return Err(ended()),
                Ok(other) => refuse(other, "the session is typing a breakpoint condition"),
            }
        };
        if let Some(s) = &mut self.slot {
            s.resume();
            not_running(m, &mut since);
        }
        Ok(typed)
    }
}

/// Answers `cmd` with `BadFrame(why)`.
fn refuse(cmd: Cmd, why: &str) {
    fn no<T>(r: Reply<T>, why: &str) {
        let _ = r.send(Err(DebugError::BadFrame(why.into())));
    }
    match cmd {
        Cmd::Step(_, r) => no(r, why),
        Cmd::Breaks(_, r) => no(r, why),
        Cmd::Frames(r) => no(r, why),
        Cmd::Site(_, _, r) => no(r, why),
        Cmd::Shapes(_, r) => no(r, why),
        Cmd::Eval(_, r) => no(r, why),
        Cmd::Watch(_, r) => no(r, why),
        Cmd::Unwatch(_, r) => no(r, why),
        Cmd::Watches(r) => no(r, why),
        Cmd::Snapshot(r) => no(r, why),
        Cmd::Rewind(r) => no(r, why),
        Cmd::Handover(r) => no(r, why),
        Cmd::Set(_, r) => no(r, why),
        Cmd::Typed(_) | Cmd::End => {}
    }
}

/// A condition's failure as the diagnostics a `BreakHit` carries.
fn diagnostics(e: DebugError) -> Vec<Diagnostic> {
    vec![match e {
        DebugError::Diagnostics(ds) => return ds,
        DebugError::Effect(m) => Diagnostic::new("debug.eval_effect", m),
        DebugError::Unavailable(m) => Diagnostic::new("debug.unavailable", m),
        DebugError::BadFrame(m) => Diagnostic::new("internal", m),
        DebugError::Ended => Diagnostic::new("internal", "the session ended"),
    }]
}

/// The caller's variable a frame returning to `ret` puts its value in, if it is one: through a
/// handled body's handler, when it has no return clause (V7 H32).
fn returns_into(m: &Machine, ret: Ret) -> Option<Var> {
    match ret {
        Ret::Var(d) | Ret::Global(_, d) => Some(d),
        Ret::Handle(k) => match m.handles.get(k as usize)?.as_ref()? {
            rec if rec.ret_clause.is_none() => returns_into(m, rec.ret?),
            _ => None,
        },
        _ => None,
    }
}

/// Takes the time since `since` off the run's deadline (A12) and off its real clock (so
/// `now-ms`, `sleep` and `timeout` do not see the pause), and restarts `since`. Time spent
/// paused, inspecting and evaluating included, is not running time.
fn not_running(m: &mut Machine, since: &mut Instant) {
    let now = Instant::now();
    let d = now.duration_since(*since);
    *since = now;
    m.budget.shift(d);
    m.clock.shift(d);
}

/// The definition that spawned the current task (`None` for the entry task).
fn task_site(m: &Machine) -> Option<String> {
    (m.cur != 0).then(|| m.task().site.clone())
}

/// A location in `task` at `node` of `map` (or just `name`, without one).
pub(super) fn at(
    task: TaskId,
    spawned_in: Option<String>,
    map: Option<&SourceMap>,
    node: NodeId,
    name: String,
) -> Location {
    Location {
        task,
        spawned_in,
        name,
        path: map.map(|s| s.path(node).to_string()),
        text: map.map(|s| s.text(node)),
    }
}

impl Hook for DebugHook {
    const ACTIVE: bool = true;

    fn before(&mut self, m: &mut Machine) -> Result<(), Fault> {
        if self.holding || !m.at_instruction() {
            return Ok(());
        }
        let prog = m.prog;
        let t = m.cur;
        let (fid, block, pc, serial) = {
            let fr = m.frames.last().expect("a frame is running");
            (fr.fun, fr.block, fr.pc, fr.serial)
        };
        let fun = &prog.funs[fid as usize];
        let marks = &fun.blocks[block as usize].marks;
        let lo = marks.partition_point(|k| (k.pc as usize) < pc);
        let hi = lo + marks[lo..].partition_point(|k| k.pc as usize == pc);
        if lo == hi {
            return Ok(());
        }
        // Read once per pc, and again after a pause (which can replace the breakpoints).
        let mut in_fun = !self.breaks.in_fun(fid).is_empty();
        // Nothing here can stop (only a breakpoint, or an interrupt, stops these modes): pass
        // every mark at once. Only marks a later step could stop at need recording, for a
        // parked `Retry` that comes back to this pc (`passed`).
        if matches!(self.mode, Mode::Finish | Mode::Continue)
            && !in_fun
            && !self.interrupt.is_requested()
        {
            if self.stoppable[fid as usize][block as usize][lo..hi].contains(&true) {
                self.passed.insert(t, (serial, block, pc, hi - 1));
            }
            return Ok(());
        }
        let maps = self.maps.clone();
        let Some(map) = maps.of(fun) else {
            return Ok(());
        };
        let start = match self.passed.get(&t) {
            Some(&(s, b, p, k)) if (s, b, p) == (serial, block, pc) => k + 1,
            _ => lo,
        };
        let here: Pc = (serial, block, pc);
        for (k, mark) in marks.iter().enumerate().take(hi).skip(start) {
            let node = mark.node;
            if (node as usize) >= map.len() {
                continue;
            }
            let stop = self.stoppable[fid as usize][block as usize][k];
            let depth = m.frames.len();
            let (ft, fdepth, fserial) = self.from;
            let mode_stops = stop
                && match self.mode {
                    Mode::Step => true,
                    Mode::Next => {
                        t == ft && (depth < fdepth || (depth == fdepth && serial == fserial))
                    }
                    Mode::Finish | Mode::Continue => false,
                };
            let matching = if in_fun {
                self.breaks.matching(fid, mark, t, here)
            } else {
                Vec::new()
            };
            // A breakpoint is consulted only where the mode would not stop anyway (B3): the
            // first whose condition holds (or fails) stops. While the interrupt is requested no
            // condition runs: the interrupt stops here, unlabelled.
            let mut hit = None;
            let mut interrupts = false;
            if !mode_stops && !matching.is_empty() {
                // `site` and `shapes` read frame 0's point from it.
                self.top = Point {
                    node,
                    finished: true,
                };
                for &i in &matching {
                    self.breaks.consulted(t, here, self.breaks.specs[i].id);
                    match self.verdict(m, i)? {
                        Verdict::Pass => {}
                        Verdict::Hit(h) => {
                            hit = Some(h);
                            break;
                        }
                        Verdict::Interrupted => {
                            interrupts = true;
                            break;
                        }
                    }
                }
            }
            if !stop && hit.is_none() && !interrupts {
                continue;
            }
            // An interrupt pauses at the first stop, whatever the mode (C5 plan, A7, B9).
            let interrupted = self.interrupt.is_requested() && self.interrupt.take();
            self.passed.insert(t, (serial, block, pc, k));
            if mode_stops || hit.is_some() || interrupted {
                // The stop is where these breakpoints' path begins: their other marks at this
                // pc pass (B2), whichever made the stop.
                for i in matching {
                    let id = self.breaks.specs[i].id;
                    self.breaks.consulted(t, here, id);
                }
                self.hit = hit;
                self.interrupted = interrupted;
                self.top = Point {
                    node,
                    finished: true,
                };
                let location = self.location(m, fun, node);
                let stop = self.stop_at(location);
                self.pause(m, stop, false)?;
                in_fun = !self.breaks.in_fun(fid).is_empty();
            }
        }
        Ok(())
    }

    fn after(&mut self, m: &mut Machine) -> Result<(), Fault> {
        // A write to a watched object (B7): its own stop, before `finish`'s.
        if let Some(w) = m.watches.pending.take() {
            self.written(m, w)?;
        }
        if self.mode != Mode::Finish || self.finish_parked {
            return Ok(());
        }
        let (t, depth, _) = self.from;
        // The finishing task's frames: the machine's while it runs, its own while it waits.
        let task = &m.tasks[t as usize];
        let len = if m.cur == t {
            m.frames.len()
        } else {
            task.frames.len()
        };
        if task.unwinding.is_some() || len >= depth {
            return Ok(());
        }
        match (self.finish_into, m.cur == t) {
            (Some(dst), true) => {
                let prog = m.prog;
                let fr = m.frames.last().expect("a caller frame");
                let fun = &prog.funs[fr.fun as usize];
                let node = fun.origin_before(fr.block, fr.pc);
                let w = fr.locals[dst as usize];
                let mut budget = show_budget();
                let value = show_raw(&m.heap, prog, w, RETURNED_BYTES, &mut budget)
                    .unwrap_or_else(|_| "…".into());
                self.top = Point {
                    node,
                    finished: true,
                };
                let location = self.location(m, fun, node);
                self.pause(
                    m,
                    Stop::Returned {
                        value: Some(value),
                        location,
                    },
                    false,
                )
            }
            // A task's first frame, or a scope or with-mutex callback: report at the next stop.
            _ => {
                self.mode = Mode::Step;
                self.pending_return = true;
                Ok(())
            }
        }
    }

    fn fault(&mut self, m: &mut Machine, f: &Fault) -> Result<(), Fault> {
        // A fault in the entry ends the run, unless a catch-fault will catch it (N7a); a stack
        // overflow it never catches.
        let last = f.ends_run() || (m.cur == 0 && !(f.catchable() && m.fault_would_be_caught()));
        // The write a faulting primitive was about to make (B8).
        release_pending(m)?;
        self.pending_return = false;
        // Usually inside the faulting statement; a deadlock or a full heap found after a step
        // can find the task parked on a `Retry`, between statements.
        if let Some(fr) = m.frames.last() {
            self.top = resting_point(m, m.cur, fr);
        } else {
            self.top = Point {
                node: NO_NODE,
                finished: false,
            };
        }
        let stop = self.fault_stop(m, f, last);
        self.pause(m, stop, last)?;
        // The faulting task unwinds: none of its frames above a catch-fault that catches it will
        // return, so a `finish` from here goes to the next stop instead.
        if self.mode == Mode::Finish {
            self.mode = Mode::Step;
        }
        Ok(())
    }

    fn applying(&mut self, _m: &mut Machine, i: usize, n: usize) {
        self.holding = i + 1 < n;
    }

    /// `finish` follows its frame by serial across a suspension, and `next` from a frame that
    /// performs stops in the clause (H32).
    fn moved(&mut self, m: &Machine, ev: Moved) {
        let (t, _, serial) = self.from;
        if m.cur != t {
            return;
        }
        if self.mode == Mode::Next {
            // A perform returns to the `handle`, whose clause runs in the frames the segment
            // left (`%apply`'s, at the top now): next stops there, as if the clause had taken
            // the place of the frame next started from. With a one-frame segment the clause is
            // as deep as that frame was, so the depth `next` compares with moves up by one.
            if let Moved::Detached(serials) = &ev
                && serials.contains(&serial)
            {
                self.from.1 = m.frames.len() + 1;
            }
            return;
        }
        if self.mode != Mode::Finish {
            return;
        }
        match ev {
            Moved::Detached(serials) if serials.contains(&serial) => self.finish_parked = true,
            Moved::Attached {
                serials,
                dropping: false,
            } if serials.contains(&serial) => {
                if let Some(i) = m.frames.iter().rposition(|f| f.serial == serial) {
                    self.from.1 = i + 1;
                    self.finish_into = returns_into(m, m.frames[i].ret);
                }
                self.finish_parked = false;
            }
            // The frame is unwound by a drop: it never returns. The finish ends at the next
            // stop, as when a task's first frame finishes.
            Moved::Attached {
                serials,
                dropping: true,
            } if serials.contains(&serial) => {
                self.finish_parked = false;
                self.mode = Mode::Step;
                self.pending_return = true;
            }
            _ => {}
        }
    }
}
