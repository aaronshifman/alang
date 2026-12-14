//! Paused debug sessions (debugger spec §3): a program runs on its own thread with a
//! `DebugHook` that pauses before source nodes and serves commands while paused.

mod compile;
mod edits;
mod evaluate;
mod hook;
mod inspect;
mod maps;
mod shape;
mod snapshot;
mod watch;

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, Sender};
use std::sync::{Arc, Mutex, PoisonError};
use std::thread::JoinHandle;
use std::time::Duration;

use alang_lower::Program;
use alang_store::{Binder, HDef, Hash, NodeId};
use alang_syntax::Diagnostic;
use alang_types::Shape;

use crate::budget::{Config, Fault};
use crate::control::{Halt, RUN_STACK, Slots};
use crate::heap::{LiveSocks, Socks};
use crate::machine::Inputs;
use crate::value::Word;
use evaluate::EvalRequest;
use hook::{Cmd, Progress, Reply};
use watch::WatchRequest;

pub use alang_store::BreakAt;
pub use compile::{compile_condition, compile_set, compile_watch};
pub use edits::{Edits, RedirectInfo};
pub use maps::Maps;
pub use snapshot::{IoKind, IoLog, IoOp, Snapshot, Snapshots};

/// How long a session waits for its next command before it ends.
pub const IDLE: Duration = Duration::from_secs(600);

/// Where a session stopped.
#[derive(Debug, Clone, PartialEq)]
pub struct Location {
    pub task: u32,
    /// The definition that spawned the task (None for the entry task).
    pub spawned_in: Option<String>,
    pub name: String,
    pub path: Option<String>,
    pub text: Option<String>,
}

impl Location {
    /// `in NAME: TEXT` (or `in NAME`), plus ` (task N, spawned in `S`)` outside the entry task.
    pub fn render(&self) -> String {
        let mut s = match &self.text {
            Some(t) => format!("in {}: {t}", self.name),
            None => format!("in {}", self.name),
        };
        if self.task != 0 {
            let site = self.spawned_in.as_deref().unwrap_or("expr");
            s.push_str(&format!(" (task {}, spawned in `{site}`)", self.task));
        }
        s
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    /// To the next stop in any task.
    Step,
    /// To the next stop in the same task that is not inside a call the current node makes.
    Next,
    /// Until the current frame returns.
    Finish,
    /// Until a breakpoint, a fault or the end.
    Continue,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Stop {
    /// Paused where a node begins (or at a breakpoint).
    Paused(Location),
    /// `finish` ended: the frame returned `value` (None: it was a task's or callback's first
    /// frame).
    Returned {
        value: Option<String>,
        location: Location,
    },
    /// The program ended. The session has ended.
    Value(String),
    Exited(i64),
    /// A fault, before it unwinds. `last`: the run ends with it (A9); the session is
    /// inspect-only.
    Fault {
        code: String,
        message: String,
        location: Option<Location>,
        backtrace: Vec<String>,
        last: bool,
    },
    /// A watched Ref or Array changed (D2a B7): `watch` (its `WatchInfo::id`), named `target`,
    /// at element `index` (`None` for a Ref), from `old` (`None` for a push) to `new`. Paused
    /// just after the write, `location` the writing frame.
    Watched {
        watch: u32,
        target: String,
        index: Option<usize>,
        old: Option<String>,
        new: String,
        /// Why the write counts as a change: `eq` found `old` and `new` different, or it
        /// could not compare them (a push, no `eq`, too large).
        change: Change,
        location: Location,
    },
}

/// Why a watched write stopped (`Stop::Watched`, D2a B7, A4): every case but `Changed` is a
/// write `eq` did not compare, which counts as a change.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Change {
    /// `eq` compared the old and new values and found them different.
    Changed,
    /// An `array-push!`: there is no old value, and the Array always changes.
    Pushed,
    /// The values have no `eq` (functions, say), so every write stops.
    NoEq,
    /// The values are too large to compare within the show budget.
    TooLarge,
}

/// A breakpoint as a session holds it (D2a B1–B3): where in its member it stops.
#[derive(Debug, Clone, PartialEq)]
pub struct BreakSpec {
    /// The front end's id for it, which a stop it makes reports.
    pub id: u32,
    /// The member its path names (`BreakTarget::member`): it can stop in every function the
    /// program has from it.
    pub member: (Hash, u32),
    /// Where in the member it stops (`BreakTarget::at`).
    pub at: BreakAt,
    /// Where `when` is typed (`BreakTarget::node`); for `Entry`, the body its entry marks.
    pub node: NodeId,
    /// A Bool expression; the breakpoint stops only when it is true (Task 4).
    pub when: Option<String>,
}

/// The breakpoint a stop was made by.
#[derive(Debug, Clone, PartialEq)]
pub struct BreakHit {
    /// The breakpoint's `BreakSpec::id`.
    pub id: u32,
    /// Its condition failed to type or faulted: the stop is made with the error (B4).
    pub error: Option<Vec<Diagnostic>>,
}

/// A breakpoint condition the session needs typed (B5): its breakpoint, where it is typed, and
/// what the paused frame's locals hold. `Session::step_with`'s typer answers it.
#[derive(Debug, Clone)]
pub struct TypeRequest {
    /// The breakpoint's `BreakSpec::id`.
    pub id: u32,
    /// Its member and node (`BreakSpec::member`, `BreakSpec::node`): where `when` is typed.
    pub member: (Hash, u32),
    pub node: NodeId,
    /// The condition's source.
    pub when: String,
    /// The paused frame's visible locals (`Session::frame_shapes`): typing at them is the
    /// fallback when `when` does not type for every instance (B4).
    pub shapes: LocalShapes,
    /// The session's program: the condition is lowered as an extension of it.
    pub prog: Arc<Program>,
}

/// A typed condition, lowered (`compile_condition`).
#[derive(Debug, Clone)]
pub struct Condition {
    /// A `lower_extension` of the session's program whose entry is the condition's probe.
    pub ext: Arc<Program>,
    /// The probe's binders (`Probe::scope`).
    pub scope: Vec<(Binder, String, bool)>,
    /// Typed for every instance of its definition: the session reuses it at any hit.
    /// Otherwise typed at the request's shapes, and reused only where the locals' shapes are
    /// those (equal shapes are the same instance).
    pub every_instance: bool,
}

/// A watch's target, lowered (`compile_watch`): a probe that gives the Ref or Array.
#[derive(Debug, Clone)]
pub struct WatchTarget {
    /// A `lower_extension` of the session's program whose entry is the target's probe.
    pub ext: Arc<Program>,
    /// The probe's binders (`Probe::scope`).
    pub scope: Vec<(Binder, String, bool)>,
    /// The element an element watch watches; `None` watches the whole Ref or Array.
    pub index: Option<usize>,
}

/// An override of a fork's local for `compile_set` to type (D2b A10, B10): `local` of the
/// paused frame at `site` is to hold what `expr` gives.
#[derive(Debug, Clone)]
pub struct SetRequest {
    /// The paused frame (`Session::frame_site(None, 0)`).
    pub site: FrameSite,
    /// The local's source name.
    pub local: String,
    /// The new value's source.
    pub expr: String,
    /// The frame's visible locals (`Session::frame_shapes`): `expr` is typed at them.
    pub shapes: LocalShapes,
    /// The session's program: the probe is lowered as an extension of it.
    pub prog: Arc<Program>,
    /// The evaluated expression the session runs (source and HIR): where the front end types
    /// a frame of it (`site.member` is `None`; `compile_set`'s `ProbeAt`).
    pub entry: Option<(String, HDef)>,
}

/// An override, typed and lowered (`compile_set`): a probe giving the new value, for
/// `Session::set_local`.
#[derive(Debug, Clone)]
pub struct SetValue {
    /// A `lower_extension` of the session's program whose entry is the probe.
    pub ext: Arc<Program>,
    /// The probe's binders (`Probe::scope`).
    pub scope: Vec<(Binder, String, bool)>,
}

/// A watch a session holds (B6).
#[derive(Debug, Clone, PartialEq)]
pub struct WatchInfo {
    /// Per session, from 1.
    pub id: u32,
    /// How stops name it (`Session::watch`'s `label`).
    pub target: String,
    pub index: Option<usize>,
    /// What it holds now, printed: the Ref or Array, or the watched element.
    pub value: String,
}

/// What a session's front end gives `Session::step_with` to type breakpoint conditions.
pub type Typer<'a> = dyn FnMut(&TypeRequest) -> Result<Condition, Vec<Diagnostic>> + 'a;

/// The typer of a front end that types no conditions (`Session::step`): `debug.no_typer`.
fn no_typer(_: &TypeRequest) -> Result<Condition, Vec<Diagnostic>> {
    Err(vec![
        Diagnostic::new(
            "debug.no_typer",
            "this session's front end can't type breakpoint conditions",
        )
        .hint("step with `Session::step_with` and a typer (`compile_condition`)"),
    ])
}

/// One task's frames while paused.
#[derive(Debug, Clone, PartialEq)]
pub struct TaskFrames {
    pub task: u32,
    pub spawned_in: Option<String>,
    /// The task the session is paused in.
    pub current: bool,
    /// Innermost first.
    pub frames: Vec<FrameInfo>,
    /// Frames left out between the 48 innermost and 16 outermost (A12).
    pub elided: usize,
}

/// A frame: where it is, and the locals in scope there by source name (`<moved>`: a reference
/// the frame no longer owns), outermost first. At a `Returned` stop the caller's frame is at its
/// call node, so the variable the call's value is about to be bound to is not listed yet.
#[derive(Debug, Clone, PartialEq)]
pub struct FrameInfo {
    /// The frame's depth from the task's innermost frame (0), elided frames counted: what
    /// `debug_eval` addresses it by (A18).
    pub index: usize,
    pub location: Location,
    pub locals: Vec<(String, String)>,
}

/// A stop, and the output the program wrote since the previous one.
#[derive(Debug, Clone, PartialEq)]
pub struct Report {
    pub stop: Stop,
    pub stdout: String,
    pub stderr: String,
    /// The run is over: the session's thread exits after this report, so nothing (frames,
    /// eval) can be asked of it any more and the session has ended. Set with `Value`, `Exited`,
    /// and a final fault the hook did not see raised (a scope's close, showing the value).
    pub last: bool,
    /// The step was interrupted (`Start::interrupt`): it paused at the first stop it reached,
    /// whatever its mode.
    pub interrupted: bool,
    /// Notes on the run, in the report of its end (`last`): its first network refusal
    /// (`net.not_allowed`, N4 plan A20).
    pub notes: Vec<Diagnostic>,
    /// The breakpoint that made this stop; `None` for a stop the step's mode made anyway (B3).
    pub breakpoint: Option<BreakHit>,
}

/// Where a frame is, for typing an expression there (`Codebase::debug_probe_held`): its member
/// (`None`: the evaluated expression) and its node. `eval` takes it back and refuses a frame
/// that has moved on since (by its serial and node).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FrameSite {
    pub task: u32,
    /// From the task's innermost frame (0).
    pub frame: usize,
    pub serial: u64,
    pub member: Option<(Hash, u32)>,
    pub node: NodeId,
}

#[derive(Debug, Clone, PartialEq)]
pub enum DebugError {
    /// The session has ended (or can only be inspected).
    Ended,
    BadFrame(String),
    Unavailable(String),
    Effect(String),
    Diagnostics(Vec<Diagnostic>),
}

/// A frame's visible locals by source name, outermost first, with what their values show of
/// their types, data types named by `(group, member)` (D1.5).
pub type LocalShapes = Vec<(String, Shape<(Hash, u32)>)>;

/// Builds the arguments to apply to the entry's value. Callable again, so a snapshot taken
/// before a replay's inputs are applied can build them again (D2b B3).
pub type Args = Arc<dyn Fn(&mut Inputs) -> Result<Vec<Word>, Fault> + Send + Sync>;

pub struct Start {
    pub prog: Arc<Program>,
    pub maps: Arc<Maps>,
    pub config: Config,
    /// Arguments to apply to the entry's value (replay).
    pub args: Option<Args>,
    /// Do not pause until the last argument is being applied (replay with inputs; false when
    /// the property has none, so its first stop is the run's first stop).
    pub hold: bool,
    pub idle: Duration,
    /// The eval pool's gate: the session takes a slot while it runs, never while paused (C5
    /// plan, A7).
    pub slots: Option<Slots>,
    /// Requested from outside to pause a running step at its next stop. It must not also be
    /// `config.halt` (the hook takes it). A request no stop took (one made while paused, or
    /// during a step that ended or faulted first) carries over: the next step pauses at its first
    /// stop. The MCP tools clear it at the end of each call. Only a stop takes it: a breakpoint
    /// condition's sub-run is halted by it (so ending or cancelling a step stops a condition
    /// that loops) but never takes it, and while it is requested no condition runs; a
    /// conditional breakpoint met then is no hit and no error, the interrupt stops there.
    pub interrupt: Halt,
    /// The breakpoints the run starts with (`Session::set_breaks` replaces them).
    pub breaks: Vec<BreakSpec>,
    /// The log the session's io goes into, across its rewinds (D2b B7; `Session::io_log`):
    /// usually a new one, which the front end may keep a handle on.
    pub log: Arc<Mutex<IoLog>>,
}

/// What a session thread runs with besides its program and state (D2b B5, B11): a session
/// keeps its own, and starts a rewound run's thread with it.
#[derive(Clone)]
pub struct Resume {
    /// The run's limits and policies, as `Start::config`.
    pub config: Config,
    /// As `Start::interrupt`.
    pub interrupt: Halt,
    /// The eval pool's gate, as `Start::slots`.
    pub slots: Option<Slots>,
    /// How long the session waits for its next command, as `Start::idle`.
    pub idle: Duration,
    /// The breakpoints (the session's current ones).
    pub breaks: Vec<BreakSpec>,
}

/// A rewind's outcome (D2b B5, B9): the snapshot's stop again, and the io the program did
/// since the snapshot was taken.
#[derive(Debug, Clone, PartialEq)]
pub struct Rewound {
    /// The snapshot's stop, as the step that made it reported it (with no output).
    pub report: Report,
    /// The io since the snapshot, oldest first.
    pub io: Vec<IoOp>,
    /// Operations of it the log did not keep (`IoLog::CAP`).
    pub io_dropped: u64,
}

/// A redefinition's outcome for the session's run (D2c B8).
#[derive(Debug, Clone, PartialEq)]
pub struct Relinked {
    /// The paused run continues on the relinked program. Otherwise (a fault stop, a final
    /// fault, an ended run) the edits are only kept: the next rewind or fork runs them.
    pub live: bool,
    /// When live, the stop the run is paused at, reported again (with no output). Its
    /// `interrupted` is always false: the re-reported stop was not reached by a step.
    pub report: Option<Report>,
}

/// A program running paused on its own thread.
pub struct Session {
    cmds: Sender<Cmd>,
    thread: Option<JoinHandle<()>>,
    /// Its program as redefined (D2c B8): what it runs, and its rewinds and forks run.
    edits: Arc<Edits>,
    /// Which snapshots are its own (D2c B10): new for each session, a fork's included, so a
    /// fork and its parent, whose edits may diverge, never rewind to each other's.
    lineage: u64,
    ended: bool,
    /// What a rewound run's thread starts with; `set_breaks` keeps its breakpoints current.
    template: Resume,
    /// The program's io, across rewinds (D2b B7).
    log: Arc<Mutex<IoLog>>,
    /// A rewind went back past io: the world no longer matches the session's state (D2b B9).
    /// Sticky.
    diverged: bool,
}

// Sessions live in the MCP worker's registry, which other threads hand requests to.
const _: () = {
    const fn send<T: Send>() {}
    send::<Session>();
};

/// A report of a session that could not run.
fn internal(message: &str) -> Report {
    Report {
        stop: Stop::Fault {
            code: "internal".into(),
            message: message.into(),
            location: None,
            backtrace: Vec::new(),
            last: true,
        },
        stdout: String::new(),
        stderr: String::new(),
        last: true,
        interrupted: false,
        notes: Vec::new(),
        breakpoint: None,
    }
}

/// A lineage no session had before (`Session::lineage`); never 0.
fn new_lineage() -> u64 {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

/// A redefinition the run did not take up (D2c B8).
fn not_live() -> Relinked {
    Relinked {
        live: false,
        report: None,
    }
}

impl Session {
    /// Runs until the first stop (or the end).
    pub fn start(s: Start) -> (Session, Report) {
        let mut session = Session {
            // Replaced by `launch`.
            cmds: mpsc::channel().0,
            thread: None,
            edits: Arc::new(Edits::new(s.prog.clone(), s.maps.clone())),
            lineage: new_lineage(),
            ended: true,
            template: Resume {
                config: s.config.clone(),
                interrupt: s.interrupt.clone(),
                slots: s.slots.clone(),
                idle: s.idle,
                breaks: s.breaks.clone(),
            },
            log: s.log.clone(),
            diverged: false,
        };
        let report = session
            .launch(move |cmds, first| hook::run(s, cmds, first))
            .unwrap_or_else(internal);
        (session, report)
    }

    /// A new session continuing from `snap` (D2b A10, B11), independent of the session that
    /// took it: with its own io log `log` (a new one, as `Start::log`), no snapshots, `r`'s
    /// limits, interrupt, pool gate and breakpoints, and no sockets (a socket the snapshot had
    /// faults `debug.socket_in_fork` on use, B8). It inherits the snapshot's watches. It starts
    /// `diverged` as the front end says (B9: the parent did io since the snapshot), sticky as
    /// any session's. It runs `edits`, the parent's current ones (D2c A18, B10): the
    /// snapshot's frames finish in the code they ran, and new calls go to the edits' code.
    /// Its lineage is its own: it rewinds only to snapshots it takes itself. Its first report
    /// is the snapshot's stop.
    pub fn fork(
        snap: &Snapshot,
        r: Resume,
        diverged: bool,
        log: Arc<Mutex<IoLog>>,
        edits: Arc<Edits>,
    ) -> (Session, Report) {
        // The edits are the snapshot's session's, as they are now: they extend its program.
        debug_assert!(Arc::ptr_eq(edits.base(), &snap.base));
        debug_assert!(edits.program().funs.len() >= snap.prog.funs.len());
        debug_assert!(edits.program().globals.len() >= snap.prog.globals.len());
        let (prog, maps) = (edits.program().clone(), edits.maps().clone());
        let mut session = Session {
            // Replaced by `launch`.
            cmds: mpsc::channel().0,
            thread: None,
            edits,
            lineage: new_lineage(),
            ended: true,
            template: r.clone(),
            log,
            diverged,
        };
        let (snap, log) = (snap.clone(), session.log.clone());
        let report = session
            .launch(move |cmds, first| {
                hook::resume(snap, prog, maps, Socks::Fork, r, log, cmds, first)
            })
            .unwrap_or_else(internal);
        (session, report)
    }

    /// Starts the session's thread running `f` (`hook::run` or `hook::resume`), and waits for
    /// its first stop; `Err` says why there is none (the session has ended).
    fn launch(
        &mut self,
        f: impl FnOnce(Receiver<Cmd>, Reply<Progress>) + Send + 'static,
    ) -> Result<Report, &'static str> {
        let (cmds, cmd_rx) = mpsc::channel();
        let (first, first_rx) = mpsc::channel();
        self.cmds = cmds;
        let thread = std::thread::Builder::new()
            .name("alang-debug".into())
            .stack_size(RUN_STACK)
            .spawn(move || f(cmd_rx, first));
        let Ok(thread) = thread else {
            self.ended = true;
            return Err("the debug session's thread did not start");
        };
        self.thread = Some(thread);
        self.ended = false;
        // The first stop is a step's: it types no conditions (B3, B5).
        self.progress(&first_rx, &mut no_typer)
            .map_err(|_| "the debug session's thread stopped")
    }

    /// A snapshot of the paused session (D2b A7, B1): its whole state, which `rewind` returns
    /// to. Refused at a fault stop (`debug.snapshot_here`); `Ended` once the run has ended.
    pub fn snapshot(&mut self) -> Result<Snapshot, DebugError> {
        let mut snap = self.ask(Cmd::Snapshot)?;
        // The log grows only while the run runs, and it is paused.
        snap.io_mark = self.log().len();
        snap.base = self.edits.base().clone();
        snap.lineage = self.lineage;
        Ok(*snap)
    }

    /// Runs `edits` from now on (D2c B8): a redefinition of this session's, made from
    /// `edits()`. A paused run hands its state over and continues on the relinked program,
    /// paused at the same stop: frames already running finish in their code, new calls run
    /// the new code. A run that can't continue (at a fault stop, a final fault, or ended)
    /// stays as it is, and the edits apply at the next rewind or fork. A live run keeps all
    /// its sockets. `Ended` if the new thread does not start.
    pub fn redefine(&mut self, edits: Arc<Edits>) -> Result<Relinked, DebugError> {
        let handed = match &self.thread {
            Some(_) if !self.ended => {
                let (reply, answer) = mpsc::channel();
                match self.cmds.send(Cmd::Handover(reply)) {
                    Ok(()) => answer.recv().unwrap_or(Err(DebugError::Ended)),
                    Err(_) => Err(DebugError::Ended),
                }
            }
            _ => Err(DebugError::Ended),
        };
        self.edits = edits;
        let (snap, live) = match handed {
            Ok(x) => x,
            // Refused (`debug.snapshot_here`): the run stays at its stop.
            Err(DebugError::Diagnostics(_)) => return Ok(not_live()),
            Err(_) => {
                self.end();
                return Ok(not_live());
            }
        };
        // The run ended without a report, as for a rewind.
        if let Some(t) = self.thread.take() {
            let _ = t.join();
        }
        let (prog, maps) = (self.edits.program().clone(), self.edits.maps().clone());
        let (r, log) = (self.template.clone(), self.log.clone());
        // Every socket is the run's own: the snapshot was taken just now.
        let socks = Socks::Rewind(live);
        let report = self
            .launch(move |cmds, first| hook::resume(*snap, prog, maps, socks, r, log, cmds, first))
            .map_err(|_| DebugError::Ended)?;
        Ok(Relinked {
            live: true,
            report: Some(report),
        })
    }

    /// Returns the session to `snap` (one of its own snapshots), paused at its stop, whatever
    /// the session is doing: paused, at a final fault, or ended (D2b A8, B5). The run it was
    /// in ends; of its sockets, those open both then and now are kept (B8). The snapshot is
    /// kept, so it can be rewound to again. The run continues with the session's current
    /// edits (D2c A18, B10): the snapshot's frames finish in the code they ran, and new calls
    /// go to the current code. `debug.no_snapshot` for a snapshot another session took (a
    /// fork's or its parent's included: `lineage`); `Ended` if the new thread does not start.
    pub fn rewind(&mut self, snap: &Snapshot) -> Result<Rewound, DebugError> {
        if snap.lineage != self.lineage {
            let d = Diagnostic::new("debug.no_snapshot", "the snapshot is another session's").hint(
                "a session rewinds only to its own snapshots; fork one to run it in a new session",
            );
            return Err(DebugError::Diagnostics(vec![d]));
        }
        let live = match self.thread.take() {
            Some(t) => {
                let (reply, answer) = mpsc::channel();
                // No table when the thread refused the rewind (it was typing a condition,
                // which `&mut self` rules out) or had exited: `End` ends a thread still
                // there, and the run restarts with no sockets.
                let live = match self.cmds.send(Cmd::Rewind(reply)) {
                    Ok(()) => answer.recv().ok().and_then(Result::ok),
                    Err(_) => None,
                };
                let _ = self.cmds.send(Cmd::End);
                let _ = t.join();
                live
            }
            None => None,
        };
        // Without the thread's table, every socket the snapshot had is gone.
        let socks = Socks::Rewind(live.unwrap_or_else(LiveSocks::default));
        // The old thread has exited: the log is complete up to the rewind.
        let (io, io_dropped) = self.log().since(snap.io_mark);
        self.diverged |= !io.is_empty() || io_dropped > 0;
        let (snap, r, log) = (snap.clone(), self.template.clone(), self.log.clone());
        let (prog, maps) = (self.edits.program().clone(), self.edits.maps().clone());
        let report = self
            .launch(move |cmds, first| hook::resume(snap, prog, maps, socks, r, log, cmds, first))
            .map_err(|_| DebugError::Ended)?;
        Ok(Rewound {
            report,
            io,
            io_dropped,
        })
    }

    /// A rewind went back past io (D2b B9): the files, sockets and console the program used
    /// may not match the session's state any more. Once set, it stays set.
    pub fn diverged(&self) -> bool {
        self.diverged
    }

    /// The session's io log, across its rewinds (D2b B7).
    pub fn io_log(&self) -> Arc<Mutex<IoLog>> {
        self.log.clone()
    }

    /// The session's io log.
    fn log(&self) -> std::sync::MutexGuard<'_, IoLog> {
        self.log.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Runs to the next stop `mode` asks for. A conditional breakpoint whose condition is not
    /// typed yet stops with `debug.no_typer` (`step_with` types them).
    pub fn step(&mut self, mode: Mode) -> Result<Report, DebugError> {
        self.step_with(mode, &mut no_typer)
    }

    /// `step`, typing the conditions of breakpoints hit on the way with `typer` (B5): the
    /// session asks for each one it has not typed for the paused instance, waiting (its time
    /// not counted, its eval slot given back) until `typer` answers. A typer that fails makes
    /// the breakpoint stop with its diagnostics (`BreakHit::error`).
    pub fn step_with(&mut self, mode: Mode, typer: &mut Typer<'_>) -> Result<Report, DebugError> {
        if self.ended {
            return Err(DebugError::Ended);
        }
        let (reply, answer) = mpsc::channel();
        if self.cmds.send(Cmd::Step(mode, reply)).is_err() {
            self.end();
            return Err(DebugError::Ended);
        }
        self.progress(&answer, typer)
    }

    /// Replaces the session's breakpoints with `specs` (B1–B3). A breakpoint stops in every
    /// mode, where the mode would not stop anyway; one whose member the program does not run
    /// is kept and never hits. Conditions already typed for a breakpoint whose id, member,
    /// node and `when` are unchanged are kept. The session keeps `specs` for a rewound run
    /// (D2b B5) even when it has ended: then it says `Ended`, but a rewind applies them.
    pub fn set_breaks(&mut self, specs: Vec<BreakSpec>) -> Result<(), DebugError> {
        // A rewound run starts with these too.
        self.template.breaks = specs.clone();
        self.ask(|reply| Cmd::Breaks(specs, reply))
    }

    /// Every live task's frames, in task order (A11, A12). `Ended` once the program has ended
    /// (`Value`, `Exited`), and after a final fault that reached the root without the hook seeing
    /// it raised (`Stop::Fault { last: true }` from a scope's close): its thread has exited.
    pub fn frames(&mut self) -> Result<Vec<TaskFrames>, DebugError> {
        self.ask(Cmd::Frames)
    }

    /// Where frame `frame` (from the innermost) of `task` (default: the paused task) is: what
    /// `debug_eval` needs to type an expression there (A18).
    pub fn frame_site(&mut self, task: Option<u32>, frame: usize) -> Result<FrameSite, DebugError> {
        self.ask(|reply| Cmd::Site(task, frame, reply))
    }

    /// The visible locals of the frame at `site` (from `frame_site`), outermost first, with what
    /// their values show of their types: what `Codebase::debug_probe_held` types an expression
    /// at (D1.5). `BadFrame` if the session has moved on from `site`.
    pub fn frame_shapes(&mut self, site: FrameSite) -> Result<LocalShapes, DebugError> {
        self.ask(|reply| Cmd::Shapes(site, reply))
    }

    /// Runs `ext` (a `lower_extension` of `program()` whose entry is a `Probe`'s def) applied to
    /// the binders `scope` (the probe's) of the frame at `site` (from `frame_site`), in the
    /// paused heap (A14), refusing effects (A15). Returns the value, printed (at most 10 000
    /// bytes). `BadFrame` if the session has moved on from `site`. The sub-run has the
    /// session's limits afresh (so it works after the run ran out of steps or time). The
    /// session is left as it was and the sub-run's steps do not count against it; but a sub-run cut short by its
    /// step budget or the heap limit leaves the objects its frames held allocated until the
    /// session ends. `halt` stops the sub-run (`eval.cancelled`); the session stays paused.
    pub fn eval(
        &mut self,
        site: FrameSite,
        ext: Program,
        scope: Vec<(Binder, String, bool)>,
        halt: Halt,
    ) -> Result<String, DebugError> {
        let req = Box::new(EvalRequest {
            site,
            ext,
            scope,
            halt,
        });
        self.ask(|reply| Cmd::Eval(req, reply))
    }

    /// Evaluates `w` (from `compile_watch`) in the frame at `site`, as `eval` does, and
    /// watches the Ref or Array it gives (B6): from then on, a write that changes it (by `eq`)
    /// stops the session just after it (`Stop::Watched`), in every mode. `label` is how stops
    /// name it. The object must be one the program made (`debug.watch_fresh` for one the
    /// expression made), and an element watch's index within the Array (`debug.watch_index`).
    /// The session holds the object (one reference) until `unwatch` or the run's end. `halt`
    /// stops the evaluation (`eval.cancelled`).
    pub fn watch(
        &mut self,
        site: FrameSite,
        w: WatchTarget,
        label: String,
        halt: Halt,
    ) -> Result<WatchInfo, DebugError> {
        let req = Box::new(WatchRequest {
            site,
            target: w,
            label,
            halt,
        });
        self.ask(|reply| Cmd::Watch(req, reply))
    }

    /// Sets locals of the paused frame at `site` (frame 0 of the paused task) to the values
    /// `sets`' probes (from `compile_set`) give, each run in that frame as `eval` runs a probe;
    /// returns the values, printed, in order (D2b A10, B10). The overrides are simultaneous:
    /// every probe sees the frame as it was, so `{x: 1, y: x}` sets `y` to the old `x`. `halt`
    /// stops the probes (`eval.cancelled`); a probe that fails or is stopped sets nothing, nor
    /// does a refusal of any name. The frame releases the values it held. Refused with
    /// `debug.set_local` for a name the frame has no local of, a `letrec` member (it has no
    /// variable of its own), a local the frame does not use after this point, and a local named
    /// twice. A closure that captured a local before keeps its own copy, and a watch on the Ref
    /// or Array it held keeps watching that object. Any session can be set; the MCP server
    /// offers it only for a fork's overrides (A10). `Ended` at a final fault.
    pub fn set_locals(
        &mut self,
        site: FrameSite,
        sets: Vec<(String, SetValue)>,
        halt: Halt,
    ) -> Result<Vec<String>, DebugError> {
        self.ask(|reply| Cmd::Set(Box::new((site, sets, halt)), reply))
    }

    /// `set_locals` of one local `name`: its new value, printed.
    pub fn set_local(
        &mut self,
        site: FrameSite,
        name: String,
        v: SetValue,
        halt: Halt,
    ) -> Result<String, DebugError> {
        let mut shown = self.set_locals(site, vec![(name, v)], halt)?;
        Ok(shown.pop().expect("one value per local"))
    }

    /// Removes watch `id`; whether there was one.
    pub fn unwatch(&mut self, id: u32) -> Result<bool, DebugError> {
        self.ask(|reply| Cmd::Unwatch(id, reply))
    }

    /// The session's watches, by id, with what each holds now.
    pub fn watches(&mut self) -> Result<Vec<WatchInfo>, DebugError> {
        self.ask(Cmd::Watches)
    }

    /// Ends the session and stops its thread.
    pub fn end(&mut self) {
        if let Some(t) = self.thread.take() {
            // The thread may have exited already; then there is no one to tell.
            let _ = self.cmds.send(Cmd::End);
            let _ = t.join();
        }
        self.ended = true;
    }

    pub fn is_ended(&self) -> bool {
        self.ended
    }

    /// What the session runs from the next handover, rewind or fork: its edits' program (D2c
    /// B8). A live redefinition hands over at once; after one the run did not take up
    /// (`Relinked::live` false), the paused run still runs the program it had.
    pub fn program(&self) -> &Arc<Program> {
        self.edits.program()
    }

    /// The session's edits (D2c B8): what it runs, what a redefinition extends, and what a
    /// fork of it runs.
    pub fn edits(&self) -> Arc<Edits> {
        self.edits.clone()
    }

    /// Records that a commit bound store member `from` to continue `to`'s original (D2c B12,
    /// `Edits::with_alias`). What the session runs is unchanged, so nothing is handed over.
    pub fn alias(&mut self, from: (Hash, u32), to: (Hash, u32)) {
        self.edits = Arc::new(self.edits.with_alias(from, to));
    }

    /// Sends the command `cmd` builds around its reply channel, and waits for the answer.
    fn ask<T>(&mut self, cmd: impl FnOnce(Reply<T>) -> Cmd) -> Result<T, DebugError> {
        if self.ended {
            return Err(DebugError::Ended);
        }
        let (reply, answer) = mpsc::channel();
        if self.cmds.send(cmd(reply)).is_err() {
            self.end();
            return Err(DebugError::Ended);
        }
        self.answer(&answer)
    }

    /// The stop `rx` reports, answering the session's requests to type a condition on the way
    /// with `typer` (B5).
    fn progress(
        &mut self,
        rx: &Receiver<Result<Progress, DebugError>>,
        typer: &mut Typer<'_>,
    ) -> Result<Report, DebugError> {
        loop {
            match self.answer(rx)? {
                Progress::Stopped(r) => return Ok(self.stopped(*r)),
                Progress::Typing(req) => {
                    let typed = typer(&req);
                    if self.cmds.send(Cmd::Typed(typed)).is_err() {
                        self.end();
                        return Err(DebugError::Ended);
                    }
                }
            }
        }
    }

    /// The answer on `rx`; a thread that dropped it without one has ended.
    fn answer<T>(&mut self, rx: &Receiver<Result<T, DebugError>>) -> Result<T, DebugError> {
        rx.recv().unwrap_or_else(|_| {
            self.end();
            Err(DebugError::Ended)
        })
    }

    /// `r`, ending the session when the program has ended (its thread exits after its last
    /// report).
    fn stopped(&mut self, r: Report) -> Report {
        if r.last || matches!(r.stop, Stop::Value(_) | Stop::Exited(_)) {
            self.end();
        }
        r
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        self.end();
    }
}
