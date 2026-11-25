//! The session thread and its hook: pausing before marked instructions, serving commands.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::mpsc::{Receiver, Sender};
use std::time::{Duration, Instant};

use alang_lower::{BlockId, Fun, FunId, Var};
use alang_store::{NO_NODE, NodeId, SourceMap};

use super::{DebugError, Location, Maps, Mode, Report, Start, Stop};
use crate::budget::{Budget, Config, Fault};
use crate::machine::{CapturedIo, Hook, Io, Machine, Outcome, Ret, TRACE_INNER};
use crate::structural::{show, show_bounded};
use crate::tasks::TaskId;

/// What the worker asks of a paused session.
pub(crate) enum Cmd {
    Step(Mode),
    End,
}

/// What a session answers.
pub(crate) enum Event {
    Stopped(Report),
    Error(DebugError),
}

/// The most bytes of a value `finish` reports.
const RETURNED_CHARS: usize = 10_000;
/// The steps showing that value may take.
const SHOW_STEPS: u64 = 100_000;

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

/// The session thread: runs the program under a `DebugHook`, then reports how it ended.
pub(crate) fn run(s: Start, cmds: Receiver<Cmd>, events: Sender<Event>) {
    let Start {
        prog,
        maps,
        config,
        args,
        hold,
        idle,
    } = s;
    let out = Rc::new(RefCell::new(CapturedIo::with_limit(config.max_stdout)));
    let mut io = SharedIo(out.clone());
    let mut budget = Budget::new(&config);
    let mut hook = DebugHook {
        maps,
        cmds,
        events,
        idle,
        mode: Mode::Step,
        from: (0, 0, 0),
        finish_into: None,
        pending_return: false,
        breaks: HashSet::new(),
        passed: HashMap::new(),
        holding: hold,
        out,
        reported: (0, 0),
    };
    let mut m = Machine::new(&prog, &mut io, &config, &mut budget);
    let args = RefCell::new(args);
    let r = m.run_with(&mut hook, &|h| match args.borrow_mut().take() {
        Some(a) => a(h),
        None => Ok(Vec::new()),
    });
    let stop = match r {
        Ok(Outcome::Value(w)) => match show(&m.heap, &prog, w, &mut *m.budget) {
            Ok(s) => Stop::Value(s),
            Err(f) => Stop::Fault {
                code: f.code.into(),
                message: f.message,
                location: None,
                backtrace: Vec::new(),
                last: true,
            },
        },
        Ok(Outcome::Exited(n)) => Stop::Exited(n),
        // Ended by the worker, or a fault the hook already reported.
        Err(_) => return,
    };
    let report = hook.report(stop);
    let _ = hook.events.send(Event::Stopped(report));
}

pub(crate) struct DebugHook {
    maps: Arc<Maps>,
    cmds: Receiver<Cmd>,
    events: Sender<Event>,
    idle: Duration,
    mode: Mode,
    /// Where the current step started: task, frame count, top frame serial.
    from: (TaskId, usize, u64),
    /// `finish`: the caller's variable the finishing frame returns into, if it returns into one.
    finish_into: Option<Var>,
    /// `finish` ended without a value: the next stop reports `Returned`.
    pending_return: bool,
    breaks: HashSet<FunId>,
    /// Per task: the frame serial, block, pc and the last mark index already passed there.
    passed: HashMap<TaskId, (u64, BlockId, usize, usize)>,
    /// Pause until the last argument is applied (replay).
    holding: bool,
    out: Rc<RefCell<CapturedIo>>,
    /// Output already reported (lengths of the captured stdout/stderr).
    reported: (usize, usize),
}

impl DebugHook {
    /// `stop` with the output written since the last report.
    fn report(&mut self, stop: Stop) -> Report {
        let out = self.out.borrow();
        let (o, e) = self.reported;
        self.reported = (out.stdout.len(), out.stderr.len());
        Report {
            stop,
            stdout: out.stdout[o..].to_string(),
            stderr: out.stderr[e..].to_string(),
        }
    }

    /// Reports `stop` and serves commands until one resumes the run. `last`: the run cannot
    /// resume; only inspection and `End` are served.
    fn pause(&mut self, m: &mut Machine, stop: Stop, last: bool) -> Result<(), Fault> {
        let report = self.report(stop);
        self.events
            .send(Event::Stopped(report))
            .map_err(|_| ended())?;
        loop {
            let paused = Instant::now();
            let cmd = self.cmds.recv_timeout(self.idle);
            // Time spent paused does not count against the run's deadline (A12).
            m.budget.shift(paused.elapsed());
            match cmd {
                Ok(Cmd::Step(_)) if last => {
                    self.events
                        .send(Event::Error(DebugError::Ended))
                        .map_err(|_| ended())?;
                }
                Ok(Cmd::Step(mode)) => {
                    self.resume(m, mode);
                    return Ok(());
                }
                Ok(Cmd::End) | Err(_) => return Err(ended()),
            }
        }
    }

    /// Starts a step in `mode` from where `m` is now.
    fn resume(&mut self, m: &Machine, mode: Mode) {
        self.mode = mode;
        self.pending_return = false;
        let top = m.frames.last();
        self.from = (m.cur, m.frames.len(), top.map_or(0, |f| f.serial));
        self.finish_into = top.and_then(|f| match f.ret {
            Ret::Var(d) | Ret::Global(_, d) => Some(d),
            _ => None,
        });
    }

    /// Where `fun`'s frame is when it is at `node` (`NO_NODE`: somewhere unknown).
    fn location(&self, m: &Machine, fun: &Fun, node: NodeId) -> Location {
        let map = self
            .maps
            .of(fun)
            .filter(|map| node != NO_NODE && (node as usize) < map.len());
        at(m, map, node, || self.maps.fun_name(fun), None)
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

/// A location in task `m.cur` at `node` of `map` (or just `name`, without one). `spawned_in`
/// overrides the task's own site (a fault re-raised from another task keeps its own).
fn at(
    m: &Machine,
    map: Option<&SourceMap>,
    node: NodeId,
    name: impl FnOnce() -> String,
    spawned_in: Option<String>,
) -> Location {
    Location {
        task: m.cur,
        spawned_in: spawned_in.or_else(|| (m.cur != 0).then(|| m.task().site.clone())),
        name: map.map_or_else(name, |s| s.name().to_string()),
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
            if (node as usize) >= map.len() || !(mark.body || map.is_stop(node)) {
                continue;
            }
            let bp = mark.body && self.breaks.contains(&fid);
            let depth = m.frames.len();
            let (ft, fdepth, fserial) = self.from;
            let want = bp
                || match self.mode {
                    Mode::Step => true,
                    Mode::Next => {
                        t == ft && (depth < fdepth || (depth == fdepth && serial == fserial))
                    }
                    Mode::Finish | Mode::Continue => false,
                };
            self.passed.insert(t, (serial, block, pc, k));
            if want {
                let location = self.location(m, fun, node);
                let stop = self.stop_at(location);
                self.pause(m, stop, false)?;
            }
        }
        Ok(())
    }

    fn after(&mut self, m: &mut Machine) -> Result<(), Fault> {
        if self.mode != Mode::Finish {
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
                let mut budget = Budget::new(&Config {
                    max_steps: SHOW_STEPS,
                    ..Config::default()
                });
                let value = show_bounded(&m.heap, prog, w, RETURNED_CHARS, &mut budget)
                    .unwrap_or_else(|_| "…".into());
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
        let last = f.ends_run() || m.cur == 0;
        self.pending_return = false;
        let mut backtrace = Vec::with_capacity(f.trace.len() + 1);
        for (i, site) in f.trace.iter().enumerate() {
            if i == TRACE_INNER && f.elided > 0 {
                backtrace.push(format!("… {} more frames", f.elided));
            }
            backtrace.push(match self.maps.with_node(site.member, site.node) {
                Some(map) => map.location(site.node),
                None => format!("in {}", self.maps.name(site.member)),
            });
        }
        let location = f.trace.first().map(|site| {
            let map = self.maps.with_node(site.member, site.node);
            at(
                m,
                map,
                site.node,
                || self.maps.name(site.member),
                f.task.clone(),
            )
        });
        let stop = Stop::Fault {
            code: f.code.into(),
            message: f.message.clone(),
            location,
            backtrace,
            last,
        };
        self.pause(m, stop, last)
    }

    fn applying(&mut self, _m: &mut Machine, i: usize, n: usize) {
        self.holding = i + 1 < n;
    }
}
