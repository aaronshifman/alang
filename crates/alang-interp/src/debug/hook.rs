//! The session thread and its hook: pausing before marked instructions, serving commands.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::mpsc::{Receiver, Sender};
use std::time::{Duration, Instant};

use alang_lower::{BlockId, Fun, FunId, Lowered, Mark, Program, Var};
use alang_store::{NO_NODE, NodeId, SourceMap};
use alang_syntax::Diagnostic;

use super::evaluate::EvalRequest;
use super::inspect::resting_point;
use super::{
    BreakAt, BreakHit, BreakSpec, DebugError, FrameSite, LocalShapes, Location, Maps, Mode, Report,
    Start, Stop, TaskFrames,
};
use crate::budget::{Budget, Config, Fault};
use crate::control::{Halt, Slot};
use crate::locate::trace_lines;
use crate::machine::{CapturedIo, Hook, Io, Machine, Moved, Ret, Shown, truncation_marker};
use crate::structural::show_raw;
use crate::tasks::TaskId;

/// Where the answer to one command goes.
pub(crate) type Reply<T> = Sender<Result<T, DebugError>>;

/// What the worker asks of a paused session. Each command carries its own reply channel, so
/// an inspection command is one variant and one arm of `DebugHook::pause`.
pub(crate) enum Cmd {
    /// Resume; the reply is the next stop.
    Step(Mode, Reply<Report>),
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
    End,
}

/// The most bytes of a value `finish` reports.
const RETURNED_BYTES: usize = 10_000;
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

/// The session's IO: captured, and readable by the hook while the machine holds it.
struct SharedIo(Rc<RefCell<CapturedIo>>);

impl Io for SharedIo {
    fn print(&mut self, s: &str) {
        self.0.borrow_mut().print(s);
    }
    fn eprint(&mut self, s: &str) {
        self.0.borrow_mut().eprint(s);
    }
    fn read_line(&mut self) -> Result<Option<String>, String> {
        self.0.borrow_mut().read_line()
    }
    fn args(&self) -> Vec<String> {
        self.0.borrow().args()
    }
}

/// The session thread: runs the program under a `DebugHook`, answering `first` with the first
/// stop, then reports how the run ended.
pub(crate) fn run(s: Start, cmds: Receiver<Cmd>, first: Reply<Report>) {
    let Start {
        prog,
        maps,
        config,
        args,
        hold,
        idle,
        slots,
        interrupt,
    } = s;
    // Held while the machine runs; `pause` gives it back while waiting for a command.
    let slot = slots.map(|s| {
        s.acquire(&Halt::new())
            .expect("an unrequested halt never refuses")
    });
    let out = Rc::new(RefCell::new(CapturedIo::with_limit(config.max_stdout)));
    let mut io = SharedIo(out.clone());
    let mut budget = Budget::new(&config);
    let mut hook = DebugHook {
        config: config.clone(),
        maps,
        cmds,
        reply: Some(first),
        idle,
        mode: Mode::Step,
        from: (0, 0, 0),
        finish_into: None,
        finish_parked: false,
        pending_return: false,
        breaks: Breaks::default(),
        hit: None,
        top: Point {
            node: NO_NODE,
            finished: true,
        },
        passed: HashMap::new(),
        // Without arguments there is nothing to hold for.
        holding: hold && args.is_some(),
        out,
        reported: Reported::default(),
        slot,
        interrupt,
        interrupted: false,
    };
    let mut m = Machine::new(&prog, &mut io, &config, &mut budget);
    let args = RefCell::new(args);
    // The run's value is shown as eval shows it, through canonical functions, before the
    // globals are released (L1 A7); paused frames' values stay raw (Q2).
    let r = m.run_shown_with(
        &mut hook,
        &|h| match args.borrow_mut().take() {
            Some(a) => a(h),
            None => Ok(Vec::new()),
        },
        None,
    );
    let stop = match r {
        Ok(Shown::Value(s)) => Stop::Value(s),
        Ok(Shown::Exited(n)) => Stop::Exited(n),
        // Ended by the worker (or idle).
        Err(f) if f.code == "debug.ended" => return,
        // A fault the hook saw as resumable can still end the run: a child's fault installed
        // in an owner unwinding out of its scope reaches the root without being raised again.
        Err(f) => hook.fault_stop(&m, &f, true),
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
        let _ = r.send(Ok(report));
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
    pub(super) maps: Arc<Maps>,
    cmds: Receiver<Cmd>,
    /// Where the next stop goes: the reply of the step command that resumed the run.
    reply: Option<Reply<Report>>,
    idle: Duration,
    mode: Mode,
    /// Where the current step started: task, frame count, top frame serial.
    from: (TaskId, usize, u64),
    /// `finish`: the caller's variable the finishing frame returns into, if it returns into one.
    finish_into: Option<Var>,
    /// `finish`: the finishing frame is in a suspended continuation (H32), so the depth of the
    /// task's frames says nothing about it until it is attached again.
    finish_parked: bool,
    /// `finish` ended without a value: the next stop reports `Returned`.
    pending_return: bool,
    breaks: Breaks,
    /// The breakpoint the stop being made hit, for its report.
    hit: Option<BreakHit>,
    /// Where the paused task's top frame is.
    pub(super) top: Point,
    /// Per task: the frame serial, block, pc and the last mark index already passed there.
    /// A parked `Retry` (await, sleep, send, recv, a global another task computes) rewinds the
    /// pc, so `before` sees the same instruction again; its marks must not stop twice. (Jumps
    /// only go forward to join blocks, so nothing else revisits a pc in one frame.)
    passed: HashMap<TaskId, (u64, BlockId, usize, usize)>,
    /// Pause until the last argument is applied (replay).
    holding: bool,
    out: Rc<RefCell<CapturedIo>>,
    /// Output already reported.
    reported: Reported,
    /// The eval pool slot the run holds (C5 plan, A7): given back while paused.
    slot: Option<Slot>,
    /// Requested from outside: pause at the next stop, whatever the mode.
    interrupt: Halt,
    /// The next report is of a stop the interrupt made.
    interrupted: bool,
}

/// How much of the captured output a report has covered.
#[derive(Clone, Copy, Default)]
struct Reported {
    /// Lengths of the captured stdout and stderr.
    stdout: usize,
    stderr: usize,
    /// Bytes of each dropped past `max_stdout`.
    stdout_dropped: usize,
    stderr_dropped: usize,
}

/// Where a task is: its top frame's serial, block and pc.
type Pc = (u64, BlockId, usize);

/// The breakpoints (B1–B3), indexed by the functions they can stop in.
#[derive(Default)]
struct Breaks {
    specs: Vec<BreakSpec>,
    /// Per function, the breakpoints (indices into `specs`) that can stop in it.
    by_fun: HashMap<FunId, Vec<InFun>>,
    /// Per task, the pc (frame serial, block, pc) breakpoints last stopped at, and which: the
    /// other marks of their paths at that pc pass (B2).
    last: HashMap<TaskId, (Pc, Vec<u32>)>,
}

/// A breakpoint that can stop in a function.
#[derive(Clone, Copy)]
struct InFun {
    /// Its index in `Breaks::specs`.
    spec: usize,
    /// The function is its member's own (or its initializer): an entry breakpoint stops at its
    /// body mark, whatever node that names.
    own: bool,
}

impl Breaks {
    /// `specs`, indexed for `prog`: a node breakpoint can stop in every function whose origin is
    /// its member (its closures too); an entry breakpoint in its member's own function or
    /// initializer (D1), or, for a member the program reaches only through its functions (a
    /// replayed property), at the body mark of `node` in those.
    fn new(prog: &Program, specs: Vec<BreakSpec>) -> Breaks {
        let mut by_fun: HashMap<FunId, Vec<InFun>> = HashMap::new();
        for (i, spec) in specs.iter().enumerate() {
            let own = match prog.members.get(&spec.member) {
                Some(Lowered::Fun { id, .. }) => Some(*id),
                Some(Lowered::Caf(g)) => Some(prog.globals[*g as usize].init),
                None => None,
            };
            match (&spec.at, own) {
                (BreakAt::Entry, Some(f)) => by_fun
                    .entry(f)
                    .or_default()
                    .push(InFun { spec: i, own: true }),
                _ => {
                    for (f, fun) in prog.funs.iter().enumerate() {
                        if fun.origin == Some(spec.member) {
                            by_fun.entry(f as FunId).or_default().push(InFun {
                                spec: i,
                                own: Some(f as FunId) == own,
                            });
                        }
                    }
                }
            }
        }
        Breaks {
            specs,
            by_fun,
            last: HashMap::new(),
        }
    }

    /// The id of the breakpoint `mark` of function `fun` hits in task `t` at `at` (frame serial,
    /// block, pc), if one does and has not stopped at that pc already.
    fn hit(&self, fun: FunId, mark: &Mark, t: TaskId, at: Pc) -> Option<u32> {
        let stopped: &[u32] = match self.last.get(&t) {
            Some((p, ids)) if *p == at => ids,
            _ => &[],
        };
        self.by_fun.get(&fun)?.iter().find_map(|b| {
            let spec = &self.specs[b.spec];
            let here = match &spec.at {
                BreakAt::Entry => mark.body && (b.own || mark.node == spec.node),
                BreakAt::Nodes(ns) => ns.contains(&mark.node),
            };
            (here && !stopped.contains(&spec.id)).then_some(spec.id)
        })
    }

    /// Records that breakpoint `id` stopped in task `t` at `at`.
    fn stopped(&mut self, t: TaskId, at: Pc, id: u32) {
        match self.last.get_mut(&t) {
            Some((p, ids)) if *p == at => ids.push(id),
            _ => {
                self.last.insert(t, (at, vec![id]));
            }
        }
    }
}

impl DebugHook {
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
    fn pause(&mut self, m: &mut Machine, stop: Stop, last: bool) -> Result<(), Fault> {
        let mut report = self.report(stop);
        if last {
            // The run's end: its notes come with it, as with a final report (`run`).
            report.notes = m.notes();
        }
        let reply = self.reply.take().ok_or_else(ended)?;
        // A paused session holds no slot (C5 plan, A7), already when its report arrives.
        if let Some(s) = &mut self.slot {
            s.suspend();
        }
        reply.send(Ok(report)).map_err(|_| ended())?;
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
                    self.breaks = Breaks::new(m.prog, specs);
                    let _ = reply.send(Ok(()));
                }
                Ok(Cmd::Frames(reply)) => {
                    let _ = reply.send(Ok(self.frames(m)));
                }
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
    fn location(&self, m: &Machine, fun: &Fun, node: NodeId) -> Location {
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
        let here = &marks[lo..hi];
        // Nothing here can stop (only a breakpoint, or an interrupt, stops these modes): pass
        // every mark at once. Only marks a later step could stop at need recording, for a
        // parked `Retry` that comes back to this pc (`passed`).
        if matches!(self.mode, Mode::Finish | Mode::Continue)
            && !self.breaks.by_fun.contains_key(&fid)
            && !self.interrupt.is_requested()
        {
            let stops = here.iter().any(|k| k.body)
                || self.maps.of(fun).is_some_and(|map| {
                    here.iter()
                        .any(|k| (k.node as usize) < map.len() && map.is_stop(k.node))
                });
            if stops {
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
        for (k, mark) in marks.iter().enumerate().take(hi).skip(start) {
            let node = mark.node;
            if (node as usize) >= map.len() {
                continue;
            }
            let stop = mark.body || map.is_stop(node);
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
            // A breakpoint is consulted only where the mode would not stop anyway (B3).
            let hit = if mode_stops {
                None
            } else {
                self.breaks.hit(fid, mark, t, (serial, block, pc))
            };
            if !stop && hit.is_none() {
                continue;
            }
            // An interrupt pauses at the first stop, whatever the mode (C5 plan, A7, B9).
            let interrupted = self.interrupt.is_requested() && self.interrupt.take();
            self.passed.insert(t, (serial, block, pc, k));
            if mode_stops || hit.is_some() || interrupted {
                if let Some(id) = hit {
                    self.breaks.stopped(t, (serial, block, pc), id);
                    self.hit = Some(BreakHit { id, error: None });
                }
                self.interrupted = interrupted;
                self.top = Point {
                    node,
                    finished: true,
                };
                let location = self.location(m, fun, node);
                let stop = self.stop_at(location);
                self.pause(m, stop, false)?;
            }
        }
        Ok(())
    }

    fn after(&mut self, m: &mut Machine) -> Result<(), Fault> {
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
