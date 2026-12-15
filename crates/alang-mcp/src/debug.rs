//! The debug session tools (debugger spec §3): a registry of paused sessions on the worker, and
//! the `debug_*` tools over it. A session runs on its own thread (`alang_interp::debug`); the
//! registry keeps at most [`MAX_SESSIONS`] open, ends the least recently used one to make room,
//! and refuses a session the image has changed under (`debug.stale`, A20).
//!
//! Sessions are pooled runs (C5 plan, A7): `debug_start`, `debug_step` and `debug_eval` are
//! validated on the worker and run off it, and a session holds an eval slot only while it runs.
//! While one of those is in flight the session is busy: other calls on it get `debug.busy`,
//! and ending it (e.g. `debug_end` or eviction) interrupts it and leaves the in-flight call to
//! end it.
//!
//! A session keeps its snapshots (D2b A7, B13): `debug_snapshot` and `debug_rewind` are pooled
//! like a step, `debug_snapshots` and `debug_drop` are answered on the worker. A session whose
//! program has ended stays open while it holds snapshots, so it can be rewound. `debug_fork`
//! starts a new session from a snapshot (B11, B14); it reads only the parent's registry entry,
//! so it works while the parent runs.
//!
//! A session has edits (D2c): `debug_redefine` checks and lowers a new definition on the
//! worker and runs it off the worker, as a rewind runs. The registry mirrors each session's
//! edits, so its forks inherit them and `debug_eval`, watches, conditions and fork overrides
//! type in its new code. A commit (`commit: true`) then runs the normal `update`, keeping the
//! redefining session open at the new generation while every other session goes stale.

use std::collections::{BTreeMap, VecDeque};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::Instant;

use alang_interp::debug::{
    BreakHit, BreakSpec, Change, Condition, DebugError, Edits, FrameSite, IDLE, IoKind, IoLog,
    IoOp, Location, Maps, Mode, RedirectInfo, Relinked, Report, Resume, Rewound, Session,
    SetRequest, SetValue, Snapshots, Start, Stop, TaskFrames, TypeRequest, WatchInfo,
    compile_condition, compile_set, compile_watch,
};
use alang_interp::{
    Budget, CapturedIo, Config, FsPolicy, Halt, Link, Phase, prepare, prepare_extension,
};
use alang_store::{Codebase, EvalContext, HDef, Hash, Held, Kind, Polymorphic, ProbeAt};
use alang_syntax::{Diagnostic, Expr, parse_eval};
use alang_types::{Opacity, Shape};
use serde_json::{Value, json};

use crate::breaks::{Break, Retarget};
use crate::tools::{
    self, ClockParam, DebugBreakParams, DebugBreaksParams, DebugEvalParams, DebugForkParams,
    DebugRedefineParams, DebugSessionParams, DebugSnapshotParams, DebugSnapshotRefParams,
    DebugStartParams, DebugStepParams, DebugUnbreakParams, DebugUnwatchParams, DebugWatchParams,
    StepMode, UpdateParams, bounded, one, run_seed, stale_notes,
};
use crate::worker::{Answer, Done, Reply, State};

/// The most sessions open at once (A12); starting another ends the least recently used.
pub const MAX_SESSIONS: usize = 4;
/// How many ended ids are remembered, so calls on them get `debug.ended`, not
/// `debug.no_session`.
const REMEMBERED: usize = 64;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// The open debug sessions, by id.
#[derive(Default)]
pub struct Sessions {
    /// The last id handed out (ids start at 1).
    next: u64,
    /// Bumped on every use: orders sessions by how recently they were used.
    tick: u64,
    open: BTreeMap<u64, Open>,
    /// Ids that ended recently, oldest first, with why.
    ended: VecDeque<(u64, &'static str)>,
}

/// A session as the registry and its in-flight work share it (C5 plan, A7).
pub struct Cell {
    /// `None` until `debug_start`'s run has started it.
    session: Mutex<Option<Session>>,
    /// A pooled call (start, step, eval) is in flight: other calls get `debug.busy`. Only the
    /// worker sets it, so a cell the worker sees idle has no one else holding `session` (an
    /// ending cell has already left the registry).
    busy: AtomicBool,
    /// The session was ended (e.g. `debug_end` or eviction) while busy: the in-flight call ends
    /// it.
    ending: AtomicBool,
    /// Pauses a running step at its next stop: the session was ended (e.g. `debug_end` or
    /// eviction) or the request was cancelled.
    interrupt: Halt,
}

impl Cell {
    fn new() -> Arc<Cell> {
        Arc::new(Cell {
            session: Mutex::new(None),
            busy: AtomicBool::new(false),
            ending: AtomicBool::new(false),
            interrupt: Halt::new(),
        })
    }

    fn lock(&self) -> MutexGuard<'_, Option<Session>> {
        lock(&self.session)
    }

    fn is_busy(&self) -> bool {
        self.busy.load(SeqCst)
    }

    /// Not busy, and its program has ended (or its start never finished). A busy cell is alive.
    fn is_ended(&self) -> bool {
        !self.is_busy() && self.lock().as_ref().is_none_or(|s| s.is_ended())
    }

    /// Ends the session now (it is paused or gone, so this does not wait on a run).
    fn end_session(&self) {
        if let Some(s) = self.lock().as_mut() {
            s.end();
        }
    }

    /// Ends the session; while a call is in flight, interrupts it and leaves the call to end
    /// it, so this never blocks on a run. (`ending` is set before `busy` is read, and the call
    /// clears `busy` before it reads `ending`: one of them ends it.)
    fn end(&self) {
        self.ending.store(true, SeqCst);
        if self.is_busy() {
            self.interrupt.request();
        } else {
            self.end_session();
        }
    }
}

/// A pooled call's hold on a busy cell. The worker makes it when it marks the cell busy, and
/// moves it into the call's pooled work. `finish` clears `busy` before the reply is sent, so
/// the client's next call never sees a stale busy; dropping it unfinished (a panic, or work
/// whose thread never started) does the same.
struct Running {
    cell: Arc<Cell>,
    done: bool,
}

impl Running {
    /// Marks `cell` busy; `None` if it already was. Only the worker calls it, so the
    /// check-and-set has no race.
    fn claim(cell: &Arc<Cell>) -> Option<Running> {
        (!cell.busy.swap(true, SeqCst)).then(|| Running {
            cell: cell.clone(),
            done: false,
        })
    }

    /// The in-flight call: `f` on the cell's session while `links` hold, then unlinks and
    /// finishes. Gives `f`'s value, whether the session's program has ended, and whether this
    /// call ended the session (it was ended meanwhile, e.g. by `debug_end` or eviction).
    fn run<T>(
        mut self,
        links: Vec<Link>,
        f: impl FnOnce(&mut Option<Session>) -> T,
    ) -> (T, bool, bool) {
        let (r, done) = {
            let mut s = self.cell.lock();
            let r = f(&mut s);
            (r, s.as_ref().is_none_or(|s| s.is_ended()))
        };
        // Unlinked: no cancellation of the request reaches the interrupt any more.
        drop(links);
        let ended = self.finish();
        (r, done, ended)
    }

    /// Clears `busy`; ends the session if it was ended meanwhile (e.g. by `debug_end` or
    /// eviction), returning whether it did.
    fn finish(&mut self) -> bool {
        if std::mem::replace(&mut self.done, true) {
            return false;
        }
        // An interrupt does not outlive its call: one a cancellation requested as the step
        // paused anyway would stop the next step at once.
        self.cell.interrupt.take();
        self.cell.busy.store(false, SeqCst);
        if self.cell.ending.load(SeqCst) {
            self.cell.end_session();
            true
        } else {
            false
        }
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        self.finish();
    }
}

/// An evaluated expression's source and HIR.
type Entry = (String, HDef);

struct Open {
    cell: Arc<Cell>,
    /// The image generation the session was started at.
    generation: u64,
    /// The registry's tick when the session was last used (least recently used ends first).
    tick: u64,
    /// When it was last used (an idle session's thread ends on its own).
    used: Instant,
    /// The evaluated expression (source and HIR), for typing `debug_eval` in its frames; None
    /// for a replay, whose entry is the check harness.
    entry: Option<Entry>,
    config: Config,
    /// Set once the session's program has read an env var: every later logged reply on it is
    /// redacted (F1 spec §6).
    env_read: Arc<AtomicBool>,
    /// The `debug_start` (or `debug_fork`) request's halt until the client uses the id;
    /// requested later means the reply was dropped.
    start_halt: Option<Halt>,
    /// The breakpoint registry's version the session last got (`Breaks::version`, D2a B9):
    /// a step re-sends the breakpoints when it has changed.
    breaks_seen: u64,
    /// The session's snapshots (D2b A7), in server memory: they keep the session open after
    /// its program ends (B13).
    snapshots: Snapshots,
    /// The session's io log (`Start::log`): how much io ran since each snapshot.
    log: Arc<Mutex<IoLog>>,
    /// `Session::diverged`, as of the session's last rewind: readable while the session runs.
    diverged: Arc<AtomicBool>,
    /// The session's edits (D2c B6), as of its last redefine, which stores them as the
    /// session takes them: readable while the session runs, for typing in its frames and for
    /// its forks (A18).
    edits: Arc<Mutex<Mirror>>,
    /// The `Mirror::version` the session last got breakpoints for (D2c B11): a step re-sends
    /// them when it has changed.
    edits_seen: u64,
    /// The codebase changed since it started, and its program and snapshots were freed then
    /// (`Sessions::free_stale`): only its id is left, for `get` to report `debug.stale`.
    freed: bool,
}

/// A session's edits, as the registry mirrors them (`Open::edits`).
struct Mirror {
    edits: Arc<Edits>,
    /// Bumped on each redefine the session takes.
    version: u64,
    /// The session itself runs older edits: a commit recorded its aliases here while the
    /// session was busy (B12). Its next step, rewind or redefine takes these first
    /// ([`catch_up`]).
    behind: bool,
}

/// A new session's mirror of `edits`.
fn mirror(edits: Arc<Edits>) -> Arc<Mutex<Mirror>> {
    Arc::new(Mutex::new(Mirror {
        edits,
        version: 0,
        behind: false,
    }))
}

/// Hands session `s` over to its mirror's edits when it is behind them (`Mirror::behind`), as
/// a redefine does, so the call about to run on it runs the commit's aliases' routes; off the
/// worker, with the cell claimed. The mark is cleared unless another commit landed meanwhile.
fn catch_up(s: &mut Session, shared: &Mutex<Mirror>) {
    let edits = {
        let m = lock(shared);
        if !m.behind {
            return;
        }
        m.edits.clone()
    };
    // A run whose new thread fails to start has ended, as the call about to run says.
    let _ = s.redefine(edits.clone());
    let mut m = lock(shared);
    if Arc::ptr_eq(&m.edits, &edits) {
        m.behind = false;
    }
}

impl Open {
    /// The session's edits as of its last redefine.
    fn edits(&self) -> Arc<Edits> {
        lock(&self.edits).edits.clone()
    }

    /// Idle for [`IDLE`]: its thread has ended on its own. A busy session is not idle.
    fn idle(&self) -> bool {
        !self.cell.is_busy() && self.used.elapsed() >= IDLE
    }

    /// Its program has ended and it holds no snapshot to rewind to (B13): nothing is left to
    /// use. A session freed as stale is not finished: it is stale.
    fn finished(&self) -> bool {
        !self.freed && self.cell.is_ended() && self.snapshots.is_empty()
    }
}

/// Why a session ended, as `debug.ended` says.
const EVICTED: &str = "it was ended to make room for a newer session (at most 4 are open; the least recently used ends)";
const IDLE_END: &str = "it was idle for 10 minutes";
const STALE: &str = "the codebase changed since it started";
const FINISHED: &str = "its program finished";
const ENDED: &str = "it was ended with `debug_end`";
/// A `debug_start` or `debug_fork` whose request was cancelled: its reply, with the id, never
/// reached the client.
const CANCELLED: &str = "the `debug_start` or `debug_fork` that started it was cancelled";
/// A `debug_fork` refused after its session was made (an override failed): its reply, an
/// error, never gave the id.
const REFUSED: &str = "the `debug_fork` that started it was refused";
/// A step after a fault that ends the run (the session is still open for inspection).
const FINAL: &str = "its run ended with a final fault; `debug_frames` and `debug_eval` still work until `debug_end`";

fn diag(code: &str, message: impl Into<String>, hint: &str) -> Vec<Diagnostic> {
    one(Diagnostic::new(code, message).hint(hint))
}

fn ended(id: u64, why: &str) -> Vec<Diagnostic> {
    diag(
        "debug.ended",
        format!("debug session {id} has ended: {why}"),
        "start a new one with `debug_start`",
    )
}

/// `debug.ended` for a run that has ended in a session that holds the snapshots `snaps` (B13):
/// the hint says to rewind to one.
fn ended_with(id: u64, why: &str, snaps: &[String]) -> Vec<Diagnostic> {
    if snaps.is_empty() {
        return ended(id, why);
    }
    let hint = format!(
        "rewind with `debug_rewind {{session, snapshot}}` (snapshots: {})",
        snaps.join(", ")
    );
    diag(
        "debug.ended",
        format!("debug session {id} has ended: {why}"),
        &hint,
    )
}

fn busy() -> Vec<Diagnostic> {
    diag(
        "debug.busy",
        "the session is still running the previous command; wait for its reply",
        "`debug_end` interrupts and ends a busy session",
    )
}

/// A session error as diagnostics (A17); `gone`: the session's program has ended; `snaps`: the
/// session's snapshots, which `debug.ended` says to rewind to (B13).
fn session_error(id: u64, gone: bool, snaps: &[String], e: DebugError) -> Vec<Diagnostic> {
    match e {
        DebugError::Ended => ended_with(id, if gone { FINISHED } else { FINAL }, snaps),
        DebugError::BadFrame(m) => diag("mcp.bad_params", m, "`debug_frames` lists the frames"),
        DebugError::Unavailable(m) => diag(
            "debug.unavailable",
            m,
            "the frame no longer holds that local; evaluate in a frame that does",
        ),
        DebugError::Effect(m) => diag(
            "debug.eval_effect",
            m,
            "`debug_eval` runs only expressions without io or async, which write no existing Ref or Array",
        ),
        DebugError::Diagnostics(ds) => ds,
    }
}

impl Sessions {
    /// Ends session `id` (if open) and remembers why. A busy session is interrupted and its
    /// in-flight call ends it: this never waits on a run.
    fn retire(&mut self, id: u64, why: &'static str) {
        if let Some(o) = self.open.remove(&id) {
            o.cell.end();
            self.ended.push_back((id, why));
            while self.ended.len() > REMEMBERED {
                self.ended.pop_front();
            }
        }
    }

    /// Makes room for one more session before it starts, so that no more than
    /// [`MAX_SESSIONS`] programs (and their heaps) are open: ends the sessions that have
    /// finished (ended, with no snapshot) or gone idle, then the least recently used. (An
    /// evicted busy session's program lives on until its in-flight call pauses and ends it.)
    fn make_room(&mut self) {
        self.sweep();
        // Sessions freed as stale hold nothing but their place.
        let stale: Vec<u64> = self
            .open
            .iter()
            .filter(|(_, o)| o.freed)
            .map(|(id, _)| *id)
            .collect();
        for id in stale {
            self.retire(id, STALE);
        }
        while self.open.len() >= MAX_SESSIONS {
            match self
                .open
                .iter()
                .min_by_key(|(_, o)| o.tick)
                .map(|(id, _)| *id)
            {
                Some(id) => self.retire(id, EVICTED),
                None => break,
            }
        }
    }

    /// Retires, without waiting on any session, those that can't be used any more: sessions
    /// whose `debug_start` was cancelled, those that finished (ended, with no snapshot) and those
    /// gone idle, so that snapshots never outlive the idle limit (B13). Done on every call that
    /// looks a session up. A session freed as stale is left for `get` to report `debug.stale`.
    fn sweep(&mut self) {
        self.retire_cancelled_starts();
        let gone: Vec<(u64, &'static str)> = self
            .open
            .iter()
            .filter_map(|(id, o)| {
                if o.finished() {
                    Some((*id, FINISHED))
                } else if !o.freed && o.idle() {
                    Some((*id, IDLE_END))
                } else {
                    None
                }
            })
            .collect();
        for (id, why) in gone {
            self.retire(id, why);
        }
    }

    /// After a change to the codebase (`State::changed`): frees every open session's snapshots
    /// now, and the program of each idle one, keeping its entry so its next call gets
    /// `debug.stale` as before. A busy session's run goes on (a change doesn't alter a run in
    /// progress): its next call retires it, as `get` does any stale session. A finished
    /// session is left to `sweep`. Session `keep`, if any, is left alone (a commit keeps its
    /// session, D2c B12: `move_to` then moves it to the new generation).
    pub(crate) fn free_stale(&mut self, keep: Option<u64>) {
        for (id, o) in self.open.iter_mut() {
            if o.freed || o.finished() || keep == Some(*id) {
                continue;
            }
            o.snapshots = Snapshots::new();
            if !o.cell.is_busy() {
                o.cell.end();
                o.freed = true;
            }
        }
    }

    /// Moves open session `id` from image generation `from` to `to`, so `get` doesn't call it
    /// stale: the change was its own commit (D2c B12). A session already stale (freed, or
    /// started before `from`) stays stale.
    pub(crate) fn move_to(&mut self, id: u64, from: u64, to: u64) {
        if let Some(o) = self
            .open
            .get_mut(&id)
            .filter(|o| !o.freed && o.generation == from)
        {
            o.generation = to;
        }
    }

    /// Registers a session (after [`Sessions::make_room`]) and returns its id.
    fn add(&mut self, mut o: Open) -> u64 {
        self.next += 1;
        self.tick += 1;
        let id = self.next;
        o.tick = self.tick;
        self.open.insert(id, o);
        // A program that ended at once is remembered as such.
        self.tidy(id);
        id
    }

    /// The open session `id`, marked used: `debug.ended` if it ended (its program finished,
    /// or it idled out), `debug.stale` (and ended) if the image changed since it started,
    /// `debug.no_session` if it never existed.
    fn get(&mut self, id: u64, generation: u64) -> Result<&mut Open, Vec<Diagnostic>> {
        // A pooled call whose program finished could not tidy the registry.
        self.sweep();
        match self.open.get(&id) {
            Some(o) if o.generation != generation => {
                self.retire(id, STALE);
                Err(diag(
                    "debug.stale",
                    format!("the codebase changed since debug session {id} started; it has ended"),
                    "start a new session with `debug_start`",
                ))
            }
            Some(o) if o.idle() => {
                self.retire(id, IDLE_END);
                Err(ended(id, IDLE_END))
            }
            Some(_) => {
                self.tick += 1;
                let tick = self.tick;
                let o = self.open.get_mut(&id).expect("just found");
                o.tick = tick;
                o.used = Instant::now();
                // The client has the id, so it had the reply.
                o.start_halt = None;
                Ok(o)
            }
            None => match self.ended.iter().find(|(e, _)| *e == id) {
                Some((_, why)) => Err(ended(id, why)),
                None => Err(diag(
                    "debug.no_session",
                    format!("there is no debug session {id}"),
                    "`debug_start` returns a session id",
                )),
            },
        }
    }

    /// The open, idle session `id` (as `get`), for a call answered on the worker; a busy one
    /// is `debug.busy`. Puts the session's `env_read` flag in `redact`, for the call's log line
    /// (F1 spec §6).
    fn idle_cell(
        &mut self,
        id: u64,
        generation: u64,
        redact: &mut Option<Arc<AtomicBool>>,
    ) -> Result<Arc<Cell>, Vec<Diagnostic>> {
        let o = self.get(id, generation)?;
        *redact = Some(o.env_read.clone());
        if o.cell.is_busy() {
            return Err(busy());
        }
        Ok(o.cell.clone())
    }

    /// After a call on session `id` answered on the worker: forgets it if its program has
    /// ended (its thread is gone) and it holds no snapshot (B13), and turns a session error into
    /// diagnostics (A17).
    fn settle<T>(&mut self, id: u64, r: Result<T, DebugError>) -> Result<T, Vec<Diagnostic>> {
        let (gone, snaps) = self.open.get(&id).map_or((true, Vec::new()), |o| {
            (o.cell.is_ended(), o.snapshots.names())
        });
        self.tidy(id);
        r.map_err(|e| session_error(id, gone, &snaps, e))
    }

    /// Retires every session whose `debug_start` was cancelled after its run's own check, so
    /// its reply was dropped and no client knows its id (A-race, F2). A busy one is left to its
    /// in-flight start, which retires it itself.
    fn retire_cancelled_starts(&mut self) {
        let gone: Vec<u64> = self
            .open
            .iter()
            .filter(|(_, o)| {
                !o.cell.is_busy() && o.start_halt.as_ref().is_some_and(Halt::is_requested)
            })
            .map(|(id, _)| *id)
            .collect();
        for id in gone {
            self.retire(id, CANCELLED);
        }
    }

    /// Forgets session `id` if its program has ended (its thread is gone) and it holds no
    /// snapshot (B13). A busy session is alive.
    fn tidy(&mut self, id: u64) {
        if self.open.get(&id).is_some_and(Open::finished) {
            self.retire(id, FINISHED);
        }
    }
}

fn location_json(l: &Location) -> Value {
    let mut v = json!({ "at": l.render(), "task": l.task, "name": l.name });
    if let Some(s) = &l.spawned_in {
        v["spawned_in"] = json!(s);
    }
    if let Some(p) = &l.path {
        v["path"] = json!(p);
    }
    if let Some(t) = &l.text {
        v["text"] = json!(t);
    }
    v
}

/// A stop as the tools report it; `ended`: the session can no longer be used at all, unless it
/// holds snapshots to rewind to (B13).
fn report_json(r: Report, ended: bool) -> Value {
    let interrupted = r.interrupted;
    let hit = r.breakpoint;
    let mut v = match r.stop {
        Stop::Paused(l) => json!({ "location": location_json(&l) }),
        Stop::Returned { value, location } => {
            json!({ "returned": value, "location": location_json(&location) })
        }
        Stop::Value(s) => json!({ "value": s }),
        Stop::Exited(n) => json!({ "exit_code": n }),
        Stop::Fault {
            code,
            message,
            location,
            backtrace,
            last,
        } => json!({
            "fault": { "code": code, "message": message },
            "location": location.as_ref().map(location_json),
            "backtrace": backtrace,
            "final": last,
        }),
        Stop::Watched {
            watch,
            target,
            index,
            old,
            new,
            change,
            location,
        } => {
            let mut w = json!({ "id": watch, "target": target, "new": new });
            if let Some(i) = index {
                w["index"] = json!(i);
            }
            // Omitted for a push.
            if let Some(o) = old {
                w["old"] = json!(o);
            }
            // Only for a write `eq` did not compare: why (A4). A push has nothing to compare
            // (its `old` is omitted).
            let why = match change {
                Change::Changed | Change::Pushed => None,
                Change::NoEq => Some("no eq"),
                Change::TooLarge => Some("too large to compare"),
            };
            if let Some(why) = why {
                w["compared"] = json!(false);
                w["why"] = json!(why);
            }
            json!({ "watch": w, "location": location_json(&location) })
        }
    };
    if !r.stdout.is_empty() {
        v["stdout"] = json!(r.stdout);
    }
    if !r.stderr.is_empty() {
        v["stderr"] = json!(r.stderr);
    }
    if interrupted {
        v["interrupted"] = json!(true);
    }
    if let Some(BreakHit { id, error }) = hit {
        v["breakpoint"] = match error {
            None => json!({ "id": id }),
            Some(ds) => json!({ "id": id, "errors": ds }),
        };
    }
    if !r.notes.is_empty() {
        v["notes"] = json!(r.notes);
    }
    if ended {
        v["ended"] = json!(true);
    }
    v
}

fn frames_json(tasks: &[TaskFrames]) -> Value {
    let tasks: Vec<Value> = tasks
        .iter()
        .map(|t| {
            let mut v = json!({
                "task": t.task,
                "current": t.current,
                "frames": t.frames.iter().map(|f| json!({
                    "frame": f.index,
                    "location": location_json(&f.location),
                    "locals": f.locals.iter().map(|(n, v)| json!({ "name": n, "value": v })).collect::<Vec<_>>(),
                })).collect::<Vec<_>>(),
            });
            if let Some(s) = &t.spawned_in {
                v["spawned_in"] = json!(s);
            }
            if t.elided > 0 {
                v["elided"] = json!(t.elided);
            }
            v
        })
        .collect();
    json!({ "tasks": tasks })
}

/// `ds`, debug_start's refusal of `e`: a refusal for leaving std's Fs unhandled says to write the
/// with-real-fs that eval would add itself (V8 Q1 = A), since a debug session runs `e` as
/// written (its probes re-check that source).
fn no_edge_handler(cx: &EvalContext, e: &Expr, mut ds: Vec<Diagnostic>) -> Vec<Diagnostic> {
    if !ds.iter().any(|d| d.code == "type.unhandled_effect") {
        return ds;
    }
    let Some(labels) = cx.edge_labels(e).filter(|l| cx.leaves_std_fs(l)) else {
        return ds;
    };
    let mut hint = "debug_start does not add with-real-fs: write (with-real-fs (fn () EXPR))";
    // Fs with other effects: eval would refuse it too, and the others need their own handlers.
    if cx.edge_handler(&labels).is_none() {
        hint = "debug_start does not add with-real-fs: write (with-real-fs (fn () EXPR)), and \
                handle the others with (handle …)";
    }
    for d in ds.iter_mut().filter(|d| d.code == "type.unhandled_effect") {
        d.hint = Some(hint.into());
    }
    ds
}

/// The session limits (eval's defaults, clamped as eval's are: A12), the seed if one was
/// given, eval's network and file policies (N4 plan A3, F1 spec §7), and the session's
/// `env_read` flag (F1 spec §6).
fn session_config(
    p: &DebugStartParams,
    seed: Option<u64>,
    config: Config,
    allow_net: bool,
    fs: &FsPolicy,
    env_read: &Arc<AtomicBool>,
) -> Config {
    let mut config = tools::limits(p.max_steps, p.timeout_ms, config);
    if let Some(s) = seed {
        config.seed = s;
    }
    config.net = tools::net_policy(allow_net);
    config.fs = fs.clone();
    config.env_read = Some(env_read.clone());
    config
}

/// What `debug_start` runs, prepared on the worker: it takes the pool's slots, pauses on
/// `interrupt` and sets `env_read` when it reads an env var. And the entry.
fn prepare_start(
    st: &mut State,
    p: &DebugStartParams,
    interrupt: &Halt,
    env_read: &Arc<AtomicBool>,
    log: &Arc<Mutex<IoLog>>,
) -> Result<(Start, Option<Entry>, Vec<Diagnostic>), Vec<Diagnostic>> {
    if p.clock == Some(ClockParam::Real) {
        return Err(diag(
            "mcp.bad_params",
            "a debug session runs on the virtual clock: time would pass while it is paused",
            "leave `clock` out; to run on the real clock, use `eval` with `clock: \"real\"`",
        ));
    }
    let seed = run_seed(&p.seed)?;
    // The server's breakpoints, as the image now is (D2a B9).
    st.breaks.refresh(&st.cb, st.generation);
    let breaks = st.breaks.specs();
    match (&p.expr, &p.replay) {
        (Some(expr), None) => {
            bounded("expr", expr)?;
            let config = session_config(p, seed, Config::default(), st.allow_net, &st.fs, env_read);
            let (d, e) = parse_eval(expr).map_err(one)?;
            let cx = st.cb.eval_context().map_err(one)?;
            let e = cx.resolve_expr(&d, &e)?;
            let checked = cx
                .check_expr(&e)
                .map_err(|ds| no_edge_handler(&cx, &e, ds))?;
            let def = cx.convert(&checked).map_err(one)?;
            let stale = stale_notes(&st.cb.stale_reached(&def).map_err(one)?, "ran");
            // Splices expand as eval's do.
            let prog = prepare(
                &st.cb,
                &cx,
                &def,
                Phase::Eval,
                &config,
                &mut Budget::new(&config),
                &mut CapturedIo::with_limit(0),
                &mut st.cache,
            )?;
            let maps = Maps::build(&st.cb, &prog, Some((expr, &def)));
            let start = Start {
                prog: Arc::new(prog),
                maps: Arc::new(maps),
                config,
                args: None,
                hold: false,
                idle: IDLE,
                slots: Some(st.pool.slots().clone()),
                interrupt: interrupt.clone(),
                breaks,
                log: log.clone(),
            };
            Ok((start, Some((expr.clone(), def)), stale))
        }
        (None, Some(r)) => {
            let replay = alang_check::replay(&st.cb, &r.property, r.implementation.as_deref())?;
            // The trial's limits, but eval's budget (the replay is paused, not a trial).
            let config = session_config(
                p,
                seed,
                replay.config.clone(),
                st.allow_net,
                &st.fs,
                env_read,
            );
            // The property's (and implementation's) stored dependencies, as an expression's.
            let names: Vec<&str> = std::iter::once(r.property.as_str())
                .chain(r.implementation.as_deref())
                .collect();
            let reached = st.cb.stale_from_names(&names).map_err(one)?;
            let stale = stale_notes(&reached, "ran");
            let maps = Maps::build(&st.cb, &replay.prog, None);
            let start = Start {
                prog: replay.prog.clone(),
                maps: Arc::new(maps),
                config,
                args: Some(replay.args_builder()),
                hold: !replay.args.is_empty(),
                idle: IDLE,
                slots: Some(st.pool.slots().clone()),
                interrupt: interrupt.clone(),
                breaks,
                log: log.clone(),
            };
            Ok((start, None, stale))
        }
        _ => Err(diag(
            "mcp.bad_params",
            "`debug_start` takes exactly one of `expr` and `replay`",
            "pass `expr` to run an expression, or `replay: {property}` to replay a failing check",
        )),
    }
}

/// Prepares the session on the worker and registers it, busy; its run to the first stop
/// happens off the worker (C5 plan, A7). A cancellation interrupts that run, and then ends the
/// session on the worker: a cancelled request's reply is dropped, so no one knows its id. A
/// cancellation after the run's own check is caught by the registry: the session keeps the
/// request's halt until its id is used, and the next debug call retires it.
pub fn start(st: &mut State, p: DebugStartParams, halt: &Halt) -> Answer {
    // Its run goes to the pool like an eval's, so it is admitted the same way (R5).
    if let Err(d) = st.pool.admit() {
        return Answer::Now(Err(one(d)));
    }
    let cell = Cell::new();
    let env_read = Arc::new(AtomicBool::new(false));
    st.redact = Some(env_read.clone());
    // The session's io goes here; the registry reads it for `debug_snapshots`.
    let log = Arc::default();
    let (start, entry, stale) = match prepare_start(st, &p, &cell.interrupt, &env_read, &log) {
        Ok(x) => x,
        Err(ds) => return Answer::Now(Err(ds)),
    };
    let config = start.config.clone();
    // As `Session::start` makes them, from the same program: no edits yet.
    let edits = Arc::new(Edits::new(start.prog.clone(), start.maps.clone()));
    st.debug.make_room();
    let running = Running::claim(&cell).expect("a new cell is idle");
    let id = st.debug.add(Open {
        cell: cell.clone(),
        generation: st.generation,
        tick: 0,
        used: Instant::now(),
        entry,
        config: config.clone(),
        env_read,
        start_halt: Some(halt.clone()),
        breaks_seen: st.breaks.version(),
        snapshots: Snapshots::new(),
        log,
        diverged: Arc::new(AtomicBool::new(false)),
        edits: mirror(edits),
        edits_seen: 0,
        freed: false,
    });
    let halt = halt.clone();
    Answer::Later(Box::new(move || {
        let link = halt.link(&cell.interrupt);
        let (report, done, ended) = running.run(vec![link], |slot| {
            let (session, report) = Session::start(start);
            *slot = Some(session);
            report
        });
        let mut out = report_json(report, done || ended);
        out["session"] = json!(id);
        if !stale.is_empty() {
            let mut notes = out["notes"].as_array().cloned().unwrap_or_default();
            notes.extend(stale.iter().map(|d| json!(d)));
            out["notes"] = json!(notes);
        }
        out["limits"] = json!({
            "max_steps": config.max_steps,
            "timeout_ms": config.timeout.as_millis() as u64,
        });
        if !halt.is_requested() {
            return Done::Reply(Ok(out));
        }
        // Retired, not just ended: a later call on the id says why.
        Done::OnWorker(Box::new(move |st| {
            st.debug.retire(id, CANCELLED);
            out["ended"] = json!(true);
            Ok(out)
        }))
    }))
}

/// Runs the session to its next stop, off the worker. A cancellation interrupts the step: it
/// pauses at the next stop and reports `"interrupted": true`. The session gets the server's
/// breakpoints first if they changed since it last did (D2a B9); a breakpoint condition it
/// needs typed is typed back on the worker (B5). When the program has ended, or the run had
/// (`debug.ended`), or it stopped at a final fault, the reply is made on the worker, naming the
/// session's snapshots (D2b B13).
pub fn step(st: &mut State, p: DebugStepParams, halt: &Halt) -> Answer {
    if let Err(d) = st.pool.admit() {
        return Answer::Now(Err(one(d)));
    }
    let mode = match p.mode {
        StepMode::Step => Mode::Step,
        StepMode::Next => Mode::Next,
        StepMode::Finish => Mode::Finish,
        StepMode::Continue => Mode::Continue,
    };
    let id = p.session;
    st.breaks.refresh(&st.cb, st.generation);
    let version = st.breaks.version();
    let (cell, current, config, edits, edits_version, shared) =
        match st.debug.get(id, st.generation) {
            Ok(o) => {
                st.redact = Some(o.env_read.clone());
                let m = lock(&o.edits);
                let current = o.breaks_seen == version && o.edits_seen == m.version;
                let edits = m.edits.clone();
                let shared = o.edits.clone();
                (
                    o.cell.clone(),
                    current,
                    o.config.clone(),
                    edits,
                    m.version,
                    shared,
                )
            }
            Err(ds) => return Answer::Now(Err(ds)),
        };
    let Some(running) = Running::claim(&cell) else {
        return Answer::Now(Err(busy()));
    };
    // Claimed: no one else holds the session (nor redefines it, so its edits stay those read
    // above), so this does not wait on a run.
    if !current {
        let specs = match session_specs(st, &edits) {
            Ok((specs, _)) => specs,
            Err(ds) => return Answer::Now(Err(ds)),
        };
        if with_session(&cell, |s| s.set_breaks(specs)).is_ok()
            && let Some(o) = st.debug.open.get_mut(&id)
        {
            o.breaks_seen = version;
            o.edits_seen = edits_version;
        }
        // A session that has ended says so when it steps.
    }
    let typer = condition_typer(st, config, edits);
    let halt = halt.clone();
    Answer::Later(Box::new(move || {
        let mut typer = typer;
        let link = halt.link(&cell.interrupt);
        let (r, done, ended) = running.run(vec![link], |s| match s {
            Some(s) => {
                // A commit while the session was busy (B12): its conditions type against the
                // aliases' routes too.
                catch_up(s, &shared);
                s.step_with(mode, &mut typer)
            }
            None => Err(DebugError::Ended),
        });
        // Only the reply of a run that ended (a final fault too) names snapshots, and a session
        // ended meanwhile has left the registry with its snapshots.
        let last = matches!(&r, Ok(r) if matches!(r.stop, Stop::Fault { last: true, .. }));
        let plain = ended || !(done || last || matches!(r, Err(DebugError::Ended)));
        let reply = move |snaps: &[String]| {
            r.map(|r| {
                let mut v = report_json(r, done || ended);
                if !snaps.is_empty() {
                    v["snapshots"] = json!(snaps);
                }
                v
            })
            .map_err(|e| session_error(id, done, snaps, e))
        };
        if plain {
            return Done::Reply(reply(&[]));
        }
        Done::OnWorker(Box::new(move |st| {
            let snaps = st.debug.open.get(&id).map(|o| o.snapshots.names());
            reply(&snaps.unwrap_or_default())
        }))
    }))
}

/// The breakpoints a session with edits `edits` gets, and which of them its edits retarget
/// (D2c B11): the server's, as [`crate::breaks::Breaks::session_specs`] gives them. Call it
/// after `Breaks::refresh`.
fn session_specs(
    st: &State,
    edits: &Edits,
) -> Result<(Vec<BreakSpec>, Vec<Retarget>), Vec<Diagnostic>> {
    // Only a redirected member's breakpoints are retargeted, and those the registry moved onto
    // a member a commit bound (B12).
    if !edits.has_redirects() && !edits.has_aliases() {
        return Ok((st.breaks.specs(), Vec::new()));
    }
    let cx = st.cb.eval_context().map_err(one)?;
    Ok(st.breaks.session_specs(&st.cb, &cx, edits))
}

/// A pooled step's typer of breakpoint conditions (B5): each request is typed on the worker
/// (`State::back`), at the image the session started at; a session the image changed under
/// gets `debug.stale` for that stop. It never touches the session's cell, which the step holds.
/// The session waits for the answer: a cancel or `debug_end` meanwhile takes effect once it
/// comes, after the worker's current job and the typing (the condition is then not run). A
/// condition on a member of the session's new code types in that code (`edits`, D2c B3).
fn condition_typer(
    st: &State,
    config: Config,
    edits: Arc<Edits>,
) -> impl FnMut(&TypeRequest) -> Result<Condition, Vec<Diagnostic>> + Send + 'static {
    let (back, generation) = (st.back.clone(), st.generation);
    move |req: &TypeRequest| {
        let (req, config, edits) = (req.clone(), config.clone(), edits.clone());
        back.call(move |st| {
            if st.generation != generation {
                return Err(diag(
                    "debug.stale",
                    "the codebase changed while the session ran",
                    "start a new session with `debug_start`",
                ));
            }
            let cx = st.cb.eval_context().map_err(one)?;
            let at = edits.member_at(req.member);
            compile_condition(&st.cb, &cx, at, &req, &config, &mut st.cache)
        })
        .unwrap_or_else(|| {
            Err(one(Diagnostic::new(
                "internal",
                "the server stopped typing the breakpoint's condition",
            )))
        })
    }
}

/// A `debug_break` call in the shape before D2a (`{session, name, enable}`): `mcp.bad_params`
/// naming both shapes (amendment A3).
pub(crate) fn old_break_shape(input: &Value) -> Option<Vec<Diagnostic>> {
    let old = ["session", "name", "enable"]
        .iter()
        .any(|k| input.get(k).is_some());
    old.then(|| {
        diag(
            "mcp.bad_params",
            "`debug_break` takes {path, when?} and is server-wide; {session, name, enable} is its old shape",
            "pass `path` (a bare definition name, as `name` was, still breaks on its entry); remove a breakpoint with `debug_unbreak {id}` instead of `enable: false`",
        )
    })
}

/// Sets a server-wide breakpoint (D2a B9): every session gets it before its next step.
pub fn set_break(st: &mut State, p: DebugBreakParams) -> Reply {
    bounded("path", &p.path)?;
    if let Some(w) = &p.when {
        bounded("when", w)?;
    }
    st.breaks.refresh(&st.cb, st.generation);
    let b = st.breaks.add(&st.cb, &p.path, p.when)?;
    Ok(break_json(b))
}

/// A breakpoint as `debug_break` and `debug_breaks` show it.
fn break_json(b: &Break) -> Value {
    let mut v = json!({ "id": b.id, "path": b.path() });
    if let Some(w) = &b.when {
        v["when"] = json!(w);
        v["typing"] = json!(if b.per_hit { "per_hit" } else { "once" });
    }
    if let Some(why) = &b.orphaned {
        v["orphaned"] = json!(why);
    }
    v
}

/// Removes a server-wide breakpoint.
pub fn unbreak(st: &mut State, p: DebugUnbreakParams) -> Reply {
    if st.breaks.remove(p.id) {
        Ok(json!({ "removed": true }))
    } else {
        Err(diag(
            "debug.no_breakpoint",
            format!("there is no breakpoint {}", p.id),
            "`debug_breaks` lists the breakpoints and their ids",
        ))
    }
}

/// The server's breakpoints, by id; with `session`, that session's watches too, or, when they
/// can't be listed (the session is busy, ended or stale), `watches_error`: the breakpoints are
/// listed anyway. With `session`, each breakpoint the session's edits retarget says how
/// (`"session"`), and the session's redirects, if any, are listed (D2c B11), from its edits'
/// mirror, even while it is busy; not for a session that has ended or gone stale.
pub fn breaks(st: &mut State, p: DebugBreaksParams) -> Reply {
    let watches = p.session.map(|id| {
        let cell = st.debug.idle_cell(id, st.generation, &mut st.redact)?;
        let r = with_session(&cell, |s| s.watches());
        st.debug.settle(id, r)
    });
    st.breaks.refresh(&st.cb, st.generation);
    let mut list: Vec<Value> = st.breaks.list().map(break_json).collect();
    // The session's view (D2c B11, A22 e, f), from its edits' mirror: readable while it is
    // busy. A session that can't be used (ended, stale) has none: `watches_error` says why.
    let edits = p
        .session
        .and_then(|id| st.debug.open.get(&id).filter(|o| !o.freed).map(Open::edits));
    let mut redirects = None;
    // (Retargeting fails only when the codebase can't be read; the list is given anyway.)
    if let Some(edits) = edits
        && let Ok((_, retargets)) = session_specs(st, &edits)
    {
        for (b, t) in st.breaks.list().zip(&mut list) {
            match retargets.iter().find(|r| r.id() == b.id) {
                Some(Retarget::Moved { to, per_hit, .. }) => {
                    t["session"] = json!({ "moved_to": member_text(&st.cb, *to) });
                    // Its `when` typed in the code it moved to, as `typing` says for the
                    // stored code.
                    if b.when.is_some() {
                        t["session"]["typing"] = json!(if *per_hit { "per_hit" } else { "once" });
                    }
                }
                Some(Retarget::Orphaned { why, .. }) => {
                    t["session"] = json!({ "orphaned": why });
                }
                None => {}
            }
        }
        if edits.has_redirects() {
            redirects = Some(redirects_json(&st.cb, &edits));
        }
    }
    let mut v = json!({ "breakpoints": list });
    if let Some(r) = redirects {
        v["redirects"] = r;
    }
    match watches {
        Some(Ok(ws)) => v["watches"] = ws.iter().map(watch_json).collect(),
        Some(Err(ds)) => {
            let d = ds.first();
            v["watches_error"] = json!({
                "code": d.map_or("internal", |d| d.code.as_str()),
                "message": d.map_or("", |d| d.message.as_str()),
            });
        }
        None => {}
    }
    Ok(v)
}

/// A watch as `debug_watch` and `debug_breaks` show it.
fn watch_json(w: &WatchInfo) -> Value {
    let mut v = json!({ "id": w.id, "target": w.target, "value": w.value });
    if let Some(i) = w.index {
        v["index"] = json!(i);
    }
    v
}

/// `f` on an idle cell's session (`Ended` if it never started).
fn with_session<T>(
    cell: &Cell,
    f: impl FnOnce(&mut Session) -> Result<T, DebugError>,
) -> Result<T, DebugError> {
    match cell.lock().as_mut() {
        Some(s) => f(s),
        None => Err(DebugError::Ended),
    }
}

pub fn frames(st: &mut State, p: DebugSessionParams) -> Reply {
    let cell = st
        .debug
        .idle_cell(p.session, st.generation, &mut st.redact)?;
    let r = with_session(&cell, |s| s.frames());
    Ok(frames_json(&st.debug.settle(p.session, r)?))
}

/// Types the expression in the frame and lowers it on the worker; its sub-run happens off the
/// worker. A cancellation halts the sub-run (`eval.cancelled`); the session stays paused.
/// `debug_end` and eviction halt it too, and the reply says so.
pub fn eval(st: &mut State, p: DebugEvalParams, halt: &Halt) -> Answer {
    if let Err(d) = st.pool.admit() {
        return Answer::Now(Err(one(d)));
    }
    let (cell, run) = match eval_prepare(st, &p) {
        Ok(x) => x,
        Err(ds) => return Answer::Now(Err(ds)),
    };
    // Idle until now: `eval_prepare` checked.
    let Some(running) = Running::claim(&cell) else {
        return Answer::Now(Err(busy()));
    };
    let (id, halt) = (p.session, halt.clone());
    Answer::Later(Box::new(move || {
        // The sub-run's own halt: the request's cancellation and the session's interrupt both
        // request it, and neither is requested by it.
        let sub = Halt::new();
        let links = vec![halt.link(&sub), cell.interrupt.link(&sub)];
        let (r, done, ended) = running.run(links, |s| match s {
            Some(s) => run(s, sub),
            None => Err(DebugError::Ended),
        });
        Done::Reply(eval_reply(id, r, done, ended))
    }))
}

/// `debug_eval`'s reply. `done`: the session's program has ended; `ended`: this call's
/// session was ended while it ran (e.g. `debug_end` or eviction). A sub-run that finished anyway
/// still says `ended`, as a step's reply does; a halted one says why it was halted.
fn eval_reply(
    id: u64,
    r: Result<Value, DebugError>,
    done: bool,
    ended: bool,
) -> Result<Value, Vec<Diagnostic>> {
    match r {
        Ok(mut v) => {
            if ended {
                v["ended"] = json!(true);
            }
            Ok(v)
        }
        Err(e) => Err(match session_error(id, done, &[], e) {
            mut ds if ended && ds.first().is_some_and(|d| d.code == "eval.cancelled") => {
                ds[0].message = "the session was ended while this ran".into();
                ds[0].hint = Some("start a new session with `debug_start`".into());
                ds
            }
            ds => ds,
        }),
    }
}

/// Where an expression in the frame at `site` is typed, as the session's `edits` say (D2c B3):
/// its definition's member (in a redefinition's source for a frame of new code), or the
/// session's evaluated expression `entry`. `None` for the check harness, which has no source.
fn probe_at<'a>(
    edits: &'a Edits,
    site: FrameSite,
    entry: &'a Option<Entry>,
) -> Option<ProbeAt<'a>> {
    match (site.member, entry) {
        (None, None) => None,
        (Some(m), None) => Some(edits.member_at(m)),
        (m, Some((src, def))) => Some(edits.probe_at(m, (src, def))),
    }
}

/// Why nothing can be typed in frame `frame`, the check harness (`probe_at` gave `None`),
/// then `advice`.
fn harness_frame(frame: usize, advice: &str) -> String {
    format!("frame {frame} is the check harness, which has no source; {advice}")
}

/// `harness_frame`'s advice to `debug_eval` and `debug_watch`.
const IN_THE_PROPERTY: &str = "use a frame of the property or what it calls";

/// `ds`, from typing an expression in the frame at `site`, with the D1.5 hint added to each
/// type mismatch on the frame's own type variables that the locals' values didn't show.
fn polymorphic_hints(
    cb: &Codebase,
    cx: &EvalContext,
    at: ProbeAt,
    s: &mut Session,
    site: FrameSite,
    shapes: &Held,
    mut ds: Vec<Diagnostic>,
) -> DebugError {
    let mut printed = None;
    for d in ds.iter_mut() {
        if let Some(poly) = cb.debug_polymorphic(cx, at, site.node, d, shapes) {
            // The frame's locals, as `debug_frames` prints them.
            let printed = printed.get_or_insert_with(|| {
                let ts = s.frames().unwrap_or_default();
                let t = ts.into_iter().find(|t| t.task == site.task);
                t.and_then(|t| t.frames.into_iter().find(|f| f.index == site.frame))
                    .map(|f| f.locals)
                    .unwrap_or_default()
            });
            let hint = polymorphic_hint(&poly, printed, shapes);
            d.hint = Some(match d.hint.take() {
                Some(h) => format!("{hint}; {h}"),
                None => hint,
            });
        }
    }
    DebugError::Diagnostics(ds)
}

/// A prepared `debug_eval`: runs its sub-run in the session, halted by the `Halt`, and gives
/// the reply.
type EvalRun = Box<dyn FnOnce(&mut Session, Halt) -> Result<Value, DebugError> + Send>;

/// `debug_eval` on the worker: the idle session's frame, the expression typed there and lowered
/// as an extension of the session's program.
fn eval_prepare(
    st: &mut State,
    p: &DebugEvalParams,
) -> Result<(Arc<Cell>, EvalRun), Vec<Diagnostic>> {
    bounded("expr", &p.expr)?;
    let State {
        cb,
        cache,
        debug,
        generation,
        redact,
        ..
    } = st;
    let cell = debug.idle_cell(p.session, *generation, redact)?;
    let o = debug.open.get(&p.session).expect("idle_cell found it");
    // Held here, so the probe can borrow from it.
    let edits = o.edits();
    let r = with_session(&cell, |s| {
        let site = s.frame_site(p.task, p.frame)?;
        let at = probe_at(&edits, site, &o.entry)
            .ok_or_else(|| DebugError::BadFrame(harness_frame(site.frame, IN_THE_PROPERTY)))?;
        let cx = cb
            .eval_context()
            .map_err(|d| DebugError::Diagnostics(one(d)))?;
        // What the frame's locals hold, read once: the expression is typed at it (D1.5).
        let shapes = cx.name_shapes(s.frame_shapes(site)?);
        let probe = cb
            .debug_probe_held(&cx, at, site.node, &p.expr, &shapes)
            .map_err(|ds| polymorphic_hints(cb, &cx, at, s, site, &shapes, ds))?;
        // The mirror's program: the session's own lags it after a commit while busy (B12).
        let base = edits.program().clone();
        let ext = prepare_extension(
            cb,
            &cx,
            &base,
            &probe.def,
            &o.config,
            &mut Budget::new(&o.config),
            &mut CapturedIo::with_limit(0),
            cache,
        )
        .map_err(DebugError::Diagnostics)?;
        let (scope, type_text, effects) = (probe.scope, probe.type_text, probe.effects.names());
        let (instance, notes) = (probe.instance, probe.notes);
        let run: EvalRun = Box::new(move |s, halt| {
            let value = s.eval(site, ext, scope, halt)?;
            let mut v = json!({ "value": value, "type": type_text, "effects": effects });
            // The type variables the locals' values showed, when there are any (D1.5).
            if !instance.is_empty() {
                let m: serde_json::Map<String, Value> = instance
                    .into_iter()
                    .map(|(a, t)| (a, Value::String(t)))
                    .collect();
                v["instance"] = Value::Object(m);
            }
            if !notes.is_empty() {
                v["notes"] = json!(notes);
            }
            Ok(v)
        });
        Ok(run)
    });
    let run = debug.settle(p.session, r)?;
    Ok((cell, run))
}

/// Watches a Ref or Array in a paused session (D2a B6): `expr` is typed in the frame and lowered
/// on the worker, as `debug_eval`'s is; its sub-run, which gives the object, happens off the
/// worker. A cancellation halts the sub-run (`eval.cancelled`) and no watch is set; the session
/// stays paused.
pub fn watch(st: &mut State, p: DebugWatchParams, halt: &Halt) -> Answer {
    if let Err(d) = st.pool.admit() {
        return Answer::Now(Err(one(d)));
    }
    let (cell, run) = match watch_prepare(st, &p) {
        Ok(x) => x,
        Err(ds) => return Answer::Now(Err(ds)),
    };
    // Idle until now: `watch_prepare` checked.
    let Some(running) = Running::claim(&cell) else {
        return Answer::Now(Err(busy()));
    };
    let (id, halt) = (p.session, halt.clone());
    Answer::Later(Box::new(move || {
        // As `eval`'s: the request's cancellation and the session's interrupt both halt it.
        let sub = Halt::new();
        let links = vec![halt.link(&sub), cell.interrupt.link(&sub)];
        let (r, done, ended) = running.run(links, |s| match s {
            Some(s) => run(s, sub),
            None => Err(DebugError::Ended),
        });
        Done::Reply(eval_reply(id, r.map(|w| watch_json(&w)), done, ended))
    }))
}

/// A prepared `debug_watch`: evaluates its target in the session, halted by the `Halt`, and
/// watches it.
type WatchRun = Box<dyn FnOnce(&mut Session, Halt) -> Result<WatchInfo, DebugError> + Send>;

/// `debug_watch` on the worker: the idle session's frame, the target typed there
/// (`compile_watch`: a Ref or an Array) and lowered as an extension of the session's program.
fn watch_prepare(
    st: &mut State,
    p: &DebugWatchParams,
) -> Result<(Arc<Cell>, WatchRun), Vec<Diagnostic>> {
    bounded("expr", &p.expr)?;
    let State {
        cb,
        cache,
        debug,
        generation,
        redact,
        ..
    } = st;
    let cell = debug.idle_cell(p.session, *generation, redact)?;
    let o = debug.open.get(&p.session).expect("idle_cell found it");
    // Held here, so the probe can borrow from it.
    let edits = o.edits();
    let r = with_session(&cell, |s| {
        let site = s.frame_site(p.task, p.frame)?;
        let at = probe_at(&edits, site, &o.entry)
            .ok_or_else(|| DebugError::BadFrame(harness_frame(site.frame, IN_THE_PROPERTY)))?;
        let cx = cb
            .eval_context()
            .map_err(|d| DebugError::Diagnostics(one(d)))?;
        let shapes = cx.name_shapes(s.frame_shapes(site)?);
        // The mirror's program: the session's own lags it after a commit while busy (B12).
        let base = edits.program().clone();
        let target = compile_watch(
            cb, &cx, at, site.node, &p.expr, &shapes, p.index, &base, &o.config, cache,
        )
        .map_err(|ds| polymorphic_hints(cb, &cx, at, s, site, &shapes, ds))?;
        let label = p.expr.clone();
        let run: WatchRun = Box::new(move |s, halt| s.watch(site, target, label, halt));
        Ok(run)
    });
    let run = debug.settle(p.session, r)?;
    Ok((cell, run))
}

/// Removes a session's watch, on the worker.
pub fn unwatch(st: &mut State, p: DebugUnwatchParams) -> Reply {
    let cell = st
        .debug
        .idle_cell(p.session, st.generation, &mut st.redact)?;
    let r = with_session(&cell, |s| s.unwatch(p.id));
    if st.debug.settle(p.session, r)? {
        Ok(json!({ "removed": true }))
    } else {
        Err(diag(
            "debug.no_watch",
            format!("there is no watch {} in debug session {}", p.id, p.session),
            "`debug_breaks` lists the watches and their ids",
        ))
    }
}

/// `mcp.bad_params` unless `name` can name a snapshot (B12).
fn snapshot_name(name: &str) -> Result<(), Vec<Diagnostic>> {
    if Snapshots::valid_name(name) {
        return Ok(());
    }
    Err(diag(
        "mcp.bad_params",
        "a snapshot name is 1 to 64 ASCII letters, digits, `_`, `.` or `-`",
        "`debug_snapshots` lists a session's snapshots; `debug_snapshot` without `name` picks \
         the next of s1, s2, …",
    ))
}

/// Snapshots the paused session off the worker, as a step runs (B14), then keeps the snapshot
/// in the session's registry on the worker, where the byte cap may still refuse it (B6). A
/// taken name and the count cap are refused before (B12). A cancelled request keeps nothing:
/// its reply, naming the snapshot, is dropped.
pub fn snapshot(st: &mut State, p: DebugSnapshotParams, halt: &Halt) -> Answer {
    if let Err(d) = st.pool.admit() {
        return Answer::Now(Err(one(d)));
    }
    if let Some(n) = &p.name
        && let Err(ds) = snapshot_name(n)
    {
        return Answer::Now(Err(ds));
    }
    let id = p.session;
    let (cell, snaps) = match st.debug.get(id, st.generation) {
        Ok(o) => {
            st.redact = Some(o.env_read.clone());
            if let Err(ds) = o.snapshots.can_add(p.name.as_deref()) {
                return Answer::Now(Err(ds));
            }
            (o.cell.clone(), o.snapshots.names())
        }
        Err(ds) => return Answer::Now(Err(ds)),
    };
    let Some(running) = Running::claim(&cell) else {
        return Answer::Now(Err(busy()));
    };
    let halt = halt.clone();
    Answer::Later(Box::new(move || {
        let (r, done, _) = running.run(Vec::new(), |s| match s {
            Some(s) => s.snapshot(),
            None => Err(DebugError::Ended),
        });
        let snap = match r {
            Ok(snap) => snap,
            Err(e) => return Done::Reply(Err(session_error(id, done, &snaps, e))),
        };
        Done::OnWorker(Box::new(move |st| {
            if halt.is_requested() {
                return Err(diag(
                    "mcp.cancelled",
                    "the request was cancelled: no snapshot was kept",
                    "take it again with `debug_snapshot`",
                ));
            }
            // A session ended meanwhile says so.
            let o = st.debug.get(id, st.generation)?;
            let (steps, tasks) = (snap.steps(), snap.tasks());
            let (name, _) = o.snapshots.add(p.name, snap)?;
            Ok(json!({ "snapshot": name, "steps": steps, "tasks": tasks }))
        }))
    }))
}

/// Rewinds the session to one of its snapshots (B5, B9): the snapshot is taken from the
/// registry on the worker, and the rewind runs off it, as a step does (B14). The session can be
/// paused, at a final fault, or ended (B13: it is live again).
pub fn rewind(st: &mut State, p: DebugSnapshotRefParams, _halt: &Halt) -> Answer {
    if let Err(d) = st.pool.admit() {
        return Answer::Now(Err(one(d)));
    }
    if let Err(ds) = snapshot_name(&p.snapshot) {
        return Answer::Now(Err(ds));
    }
    let id = p.session;
    let (cell, snap, diverged, snaps, shared) = match st.debug.get(id, st.generation) {
        Ok(o) => {
            st.redact = Some(o.env_read.clone());
            match o.snapshots.get(&p.snapshot) {
                Ok(snap) => (
                    o.cell.clone(),
                    snap,
                    o.diverged.clone(),
                    o.snapshots.names(),
                    o.edits.clone(),
                ),
                Err(ds) => return Answer::Now(Err(ds)),
            }
        }
        Err(ds) => return Answer::Now(Err(ds)),
    };
    let Some(running) = Running::claim(&cell) else {
        return Answer::Now(Err(busy()));
    };
    Answer::Later(Box::new(move || {
        let (r, done, ended) = running.run(Vec::new(), |s| match s {
            Some(s) => {
                // The rewound run runs the session's edits: a commit's too (B12).
                catch_up(s, &shared);
                let r = s.rewind(&snap);
                diverged.store(s.diverged(), SeqCst);
                r
            }
            None => Err(DebugError::Ended),
        });
        Done::Reply(
            r.map(|r| rewound_json(r, &p.snapshot, done || ended))
                .map_err(|e| session_error(id, done, &snaps, e)),
        )
    }))
}

/// `debug_rewind`'s reply (A13 (a)): the snapshot's stop, which snapshot, and the io since it
/// when there was any (the session has diverged).
fn rewound_json(r: Rewound, name: &str, ended: bool) -> Value {
    let Rewound {
        report,
        io,
        io_dropped,
    } = r;
    let mut v = report_json(report, ended);
    v["rewound"] = json!(name);
    if !io.is_empty() || io_dropped > 0 {
        v["diverged"] = json!(true);
        v["io"] = io.iter().map(io_json).collect();
        if io_dropped > 0 {
            v["io_dropped"] = json!(io_dropped);
        }
    }
    v
}

/// An io operation as `debug_rewind` lists it: its `count` only when it stands for several.
fn io_json(o: &IoOp) -> Value {
    let kind = match o.kind {
        IoKind::Console => "console",
        IoKind::File => "file",
        IoKind::Network => "network",
    };
    let mut v = json!({ "kind": kind, "op": o.op, "write": o.write });
    if let Some(t) = &o.target {
        v["target"] = json!(t);
    }
    if o.count > 1 {
        v["count"] = json!(o.count);
    }
    v
}

/// Lists a session's snapshots on the worker, with how many io operations ran since each
/// (dropped ones too), also while the session runs.
pub fn snapshots(st: &mut State, p: DebugSessionParams) -> Reply {
    let State {
        debug,
        generation,
        redact,
        ..
    } = st;
    let o = debug.get(p.session, *generation)?;
    *redact = Some(o.env_read.clone());
    let log = lock(&o.log);
    let list: Vec<Value> = o
        .snapshots
        .list()
        .map(|(name, s)| {
            let io_since = log.ops_since(s.io_mark());
            json!({ "name": name, "steps": s.steps(), "tasks": s.tasks(), "io_since": io_since })
        })
        .collect();
    Ok(json!({ "snapshots": list, "diverged": o.diverged.load(SeqCst) }))
}

/// Drops a session's snapshot on the worker, also while the session runs. A session whose
/// program has ended ends with its last snapshot (B13).
pub fn drop_snapshot(st: &mut State, p: DebugSnapshotRefParams) -> Reply {
    snapshot_name(&p.snapshot)?;
    let State {
        debug,
        generation,
        redact,
        ..
    } = st;
    let o = debug.get(p.session, *generation)?;
    *redact = Some(o.env_read.clone());
    let dropped = o.snapshots.drop(&p.snapshot);
    debug.tidy(p.session);
    Ok(json!({ "dropped": dropped }))
}

/// Starts a new session from a snapshot of `p.session` (D2b A10, B11, B14), paused at the
/// snapshot's stop, and overrides locals of its paused frame. On the worker: the parent's
/// registry entry gives the snapshot (so the parent may be running), its entry and limits, and
/// the io it did since the snapshot (the fork starts diverged when there was any, B9); the fork
/// is registered busy, with the server's breakpoints and its own `env_read` flag, set if the
/// parent's is (its heap may hold what the parent read). Off the worker: the fork's thread
/// starts, and the overrides are typed back on the worker (as `condition_typer` types a
/// condition) and set in the paused frame at once (`set_locals`). A failed override leaves the
/// fork to be retired on the worker, which ends it: the reply is the error and no session is
/// left. A cancellation is handled as `start`'s.
pub fn fork(st: &mut State, p: DebugForkParams, halt: &Halt) -> Answer {
    if let Err(d) = st.pool.admit() {
        return Answer::Now(Err(one(d)));
    }
    if let Err(ds) = snapshot_name(&p.snapshot) {
        return Answer::Now(Err(ds));
    }
    let set = p.set.unwrap_or_default();
    for expr in set.values() {
        if let Err(ds) = bounded("set", expr) {
            return Answer::Now(Err(ds));
        }
    }
    let parent = p.session;
    let (snap, entry, config, read, io, edits) = match st.debug.get(parent, st.generation) {
        Ok(o) => match o.snapshots.get(&p.snapshot) {
            Ok(snap) => {
                let io = lock(&o.log).since(snap.io_mark());
                (
                    snap,
                    o.entry.clone(),
                    o.config.clone(),
                    o.env_read.load(SeqCst),
                    io,
                    // The parent's edits as they are now (D2c A18).
                    o.edits(),
                )
            }
            Err(ds) => {
                st.redact = Some(o.env_read.clone());
                return Answer::Now(Err(ds));
            }
        },
        Err(ds) => return Answer::Now(Err(ds)),
    };
    let diverged = !io.0.is_empty() || io.1 > 0;
    let cell = Cell::new();
    let env_read = Arc::new(AtomicBool::new(read));
    st.redact = Some(env_read.clone());
    let config = Config {
        env_read: Some(env_read.clone()),
        ..config
    };
    // The server's breakpoints, as the image now is (D2a B9, A10), retargeted for the edits
    // the fork inherits (D2c B11): its mirror starts at the version it has seen.
    st.breaks.refresh(&st.cb, st.generation);
    let breaks = match session_specs(st, &edits) {
        Ok((specs, _)) => specs,
        Err(ds) => return Answer::Now(Err(ds)),
    };
    let resume = Resume {
        config: config.clone(),
        interrupt: cell.interrupt.clone(),
        slots: Some(st.pool.slots().clone()),
        idle: IDLE,
        breaks,
    };
    let log: Arc<Mutex<IoLog>> = Arc::default();
    st.debug.make_room();
    let running = Running::claim(&cell).expect("a new cell is idle");
    let id = st.debug.add(Open {
        cell: cell.clone(),
        generation: st.generation,
        tick: 0,
        used: Instant::now(),
        entry: entry.clone(),
        config: config.clone(),
        env_read,
        start_halt: Some(halt.clone()),
        breaks_seen: st.breaks.version(),
        snapshots: Snapshots::new(),
        log: log.clone(),
        diverged: Arc::new(AtomicBool::new(diverged)),
        edits: mirror(edits.clone()),
        edits_seen: 0,
        freed: false,
    });
    let typer = set_typer(st, config, edits.clone());
    let (halt, name) = (halt.clone(), p.snapshot);
    Answer::Later(Box::new(move || {
        // The overrides' sub-runs: the request's cancellation and the fork's interrupt (ending
        // it, e.g. by eviction) both halt them, as an eval's.
        let sub = Halt::new();
        let links = vec![halt.link(&sub), cell.interrupt.link(&sub)];
        let (r, done, ended) = running.run(links, |slot| {
            let (s, report) = Session::fork(&snap, resume, diverged, log, edits);
            let s = slot.insert(s);
            // A failed override leaves the fork to the retire below, which ends it: so no sweep
            // meanwhile can retire it as finished.
            set_locals(s, set, &entry, &typer, &sub).map(|shown| (report, shown))
        });
        let (report, shown) = match r {
            Ok(x) => x,
            Err(e) => {
                // As an eval's: a fork ended while an override ran says so.
                let ds = eval_reply(id, Err(e), done, ended).expect_err("an error");
                let why = if halt.is_requested() {
                    CANCELLED
                } else {
                    REFUSED
                };
                return Done::OnWorker(Box::new(move |st| {
                    st.debug.retire(id, why);
                    Err(ds)
                }));
            }
        };
        let mut out = report_json(report, done || ended);
        out["session"] = json!(id);
        out["forked_from"] = json!({ "session": parent, "snapshot": name });
        if !shown.is_empty() {
            out["set"] = json!(shown);
        }
        let (io, io_dropped) = io;
        if diverged {
            out["diverged"] = json!(true);
            out["io"] = io.iter().map(io_json).collect();
            if io_dropped > 0 {
                out["io_dropped"] = json!(io_dropped);
            }
        }
        if !halt.is_requested() {
            return Done::Reply(Ok(out));
        }
        // Retired, not just ended: a later call on the id says why.
        Done::OnWorker(Box::new(move |st| {
            st.debug.retire(id, CANCELLED);
            out["ended"] = json!(true);
            Ok(out)
        }))
    }))
}

/// A fork's typer of overrides (B10, B14): types the requests back on the worker
/// (`State::back`), in one job, at the image the parent started at, as `condition_typer` types
/// a condition. Stops at the first that fails.
type SetTyper = Box<dyn Fn(Vec<SetRequest>) -> Result<Vec<SetValue>, Vec<Diagnostic>> + Send>;

/// The `SetTyper` of a fork with limits `config` and edits `edits` (D2c A18): an override in
/// a frame of new code types in that code (B3).
fn set_typer(st: &State, config: Config, edits: Arc<Edits>) -> SetTyper {
    let (back, generation) = (st.back.clone(), st.generation);
    Box::new(move |reqs| {
        let (config, edits) = (config.clone(), edits.clone());
        back.call(move |st| {
            if st.generation != generation {
                return Err(diag(
                    "debug.stale",
                    "the codebase changed while the fork started",
                    "start a new session with `debug_start`",
                ));
            }
            let cx = st.cb.eval_context().map_err(one)?;
            reqs.iter()
                .map(|req| {
                    // The check harness, as `session_error` reports a bad frame.
                    let at = probe_at(&edits, req.site, &req.entry).ok_or_else(|| {
                        let m = harness_frame(
                            req.site.frame,
                            "a fork overrides locals of the frame its snapshot paused in",
                        );
                        diag(
                            "mcp.bad_params",
                            m,
                            "fork from a snapshot taken in the property or what it calls",
                        )
                    })?;
                    compile_set(&st.cb, &cx, at, req, &config, &mut st.cache)
                })
                .collect()
        })
        .unwrap_or_else(|| {
            Err(one(Diagnostic::new(
                "internal",
                "the server stopped typing the fork's override",
            )))
        })
    })
}

/// Sets `set`'s locals in the paused frame of the fork `s` (frame 0 of the paused task, A10)
/// at once (B10): all are typed by `typer` against the frame's locals as they are (in `entry`,
/// the session's evaluated expression, when the frame is its), then evaluated, then written,
/// so no override sees another's value; `halt` stops them (none is typed once it is
/// requested). Gives the values as set, printed. Any failure sets nothing.
fn set_locals(
    s: &mut Session,
    set: BTreeMap<String, String>,
    entry: &Option<Entry>,
    typer: &SetTyper,
    halt: &Halt,
) -> Result<BTreeMap<String, String>, DebugError> {
    if set.is_empty() {
        return Ok(BTreeMap::new());
    }
    let site = s.frame_site(None, 0)?;
    let shapes = s.frame_shapes(site)?;
    let reqs: Vec<SetRequest> = set
        .iter()
        .map(|(local, expr)| SetRequest {
            site,
            local: local.clone(),
            expr: expr.clone(),
            shapes: shapes.clone(),
            prog: s.program().clone(),
            entry: entry.clone(),
        })
        .collect();
    // A cancelled or ended fork types nothing.
    if halt.is_requested() {
        return Err(DebugError::Diagnostics(one(Diagnostic::new(
            "eval.cancelled",
            "the fork was cancelled before its overrides were typed",
        ))));
    }
    let values = typer(reqs).map_err(DebugError::Diagnostics)?;
    let locals: Vec<String> = set.into_keys().collect();
    let sets = locals.iter().cloned().zip(values).collect();
    let shown = s.set_locals(site, sets, halt.clone())?;
    Ok(locals.into_iter().zip(shown).collect())
}

/// The hint for a probe's type mismatch on the frame's own type variables that the locals'
/// values didn't show (D1.5): which locals have them, and why each one's value doesn't show
/// them. `printed` is the locals as `debug_frames` prints them, `shapes` what their values
/// show.
fn polymorphic_hint(poly: &Polymorphic, printed: &[(String, String)], shapes: &Held) -> String {
    let tick = |xs: &[String]| xs.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>();
    let (def, vars) = (&poly.def, tick(&poly.vars).join(", "));
    let advice = "read values with `debug_frames`, or break in a caller where the type is concrete";
    // How a local prints: the innermost binding of a name is the one in scope. Its `value`
    // leaves out a moved or unprintable one.
    let shown = |n: &str| {
        printed
            .iter()
            .rev()
            .find(|(m, _)| m == n)
            .map(|(_, v)| v.as_str())
    };
    let value = |n: &str| shown(n).filter(|v| *v != "<moved>" && *v != "…");
    let is = match poly.vars.len() {
        1 => "is",
        _ => "are",
    };
    // Why a local's value doesn't show the variables.
    let why = |x: &str| -> String {
        let shape = shapes.iter().rev().find(|(n, _)| n == x).map(|(_, s)| s);
        match (shape, value(x)) {
            (Some(Shape::Opaque(Opacity::Function)), _) => {
                format!("`{x}` is a function, and a function's type can't be read from its value")
            }
            (Some(Shape::Opaque(Opacity::Object)), _) => format!(
                "`{x}` holds a runtime object (a task, channel or code), and its type can't be \
                 read from its value"
            ),
            (Some(Shape::Opaque(Opacity::Cut)), _) => {
                format!("`{x}`'s value is too large to read its type from")
            }
            (_, Some(v)) => format!("`{x}` holds `{v}`, which doesn't show what {vars} {is}"),
            (Some(Shape::Opaque(Opacity::Unknown)), None) if shown(x) == Some("<moved>") => {
                format!("`{x}` was moved or freed, so its value can't be read here")
            }
            (_, None) => format!("`{x}`'s value can't be read here"),
        }
    };
    match poly.locals.as_slice() {
        [] => {
            let (are, stays, value) = match poly.vars.len() {
                1 => (
                    "is a type variable",
                    "it stays a type variable",
                    "a value of that type",
                ),
                _ => (
                    "are type variables",
                    "they stay type variables",
                    "values of those types",
                ),
            };
            format!(
                "{vars} {are} of `{def}` that no local's value here shows, so {stays} and \
                 {value} can't be used at a concrete type; {advice}"
            )
        }
        xs => {
            let whys: Vec<String> = xs.iter().map(|x| why(x)).collect();
            let (who, are) = match xs {
                [x] => (format!("`{x}`"), "is"),
                _ => (tick(xs).join(", "), "are"),
            };
            format!(
                "{who} {are} polymorphic in `{def}` ({vars}); {}; {advice}",
                whys.join("; ")
            )
        }
    }
}

/// Redefines a `def` term for this session only (D2c A15, B13): on the worker, the new source
/// is checked at the old type (`Codebase::debug_redefinition`) and lowered into the session's
/// edits; off it, the session gets the server's breakpoints and runs the new edits
/// (`Session::redefine`), as a rewind runs: a paused run continues on the relinked program,
/// paused where it was; a run at a fault stop, a final fault or ended only keeps the edits
/// (`"live": false`). The registry's mirror of the edits is updated as the session takes
/// them, before the cell is idle again; the reply is made back on the worker, after the
/// commit `commit: true` asks for (A19, B12). It runs no program, so a cancellation does not
/// stop it.
pub fn redefine(st: &mut State, p: DebugRedefineParams, _halt: &Halt) -> Answer {
    if let Err(d) = st.pool.admit() {
        return Answer::Now(Err(one(d)));
    }
    let id = p.session;
    let prepared = redefine_prepare(st, p);
    let (cell, shared, edits, r, snaps, specs, commit) = match prepared {
        Ok(x) => x,
        Err(ds) => return Answer::Now(Err(ds)),
    };
    // Idle until now: `redefine_prepare` checked, on this worker.
    let Some(running) = Running::claim(&cell) else {
        return Answer::Now(Err(busy()));
    };
    // The server's breakpoints, which `redefine_prepare` refreshed (D2a B9) and retargeted for
    // the new edits (D2c B11).
    let version = st.breaks.version();
    let sent = edits.clone();
    Answer::Later(Box::new(move || {
        // Whether the session got the breakpoints, and the mirror's version once it took the
        // edits (it does even when its new run's thread fails to start).
        let ((relinked, breaks, took), done, ended) = running.run(Vec::new(), |s| match s {
            Some(s) => {
                // An ended run keeps them for its next rewind (`set_breaks`).
                let breaks = s.set_breaks(specs).is_ok();
                // A commit's aliases (B12) are recorded on the mirror, by the worker, possibly
                // after this redefine was prepared without them (a pipelined call): they are
                // carried over, both into what the session takes and into what the mirror
                // stores, so one landing while the session takes the edits is kept too.
                let before = lock(&shared).edits.clone();
                let sent = Arc::new(sent.with_aliases_from(&before));
                let relinked = s.redefine(sent);
                // Stored while the cell is busy, as a rewind stores `diverged`: a call on the
                // session after this one sees these edits.
                let mut m = lock(&shared);
                // Caught up, unless a commit landed meanwhile (`Mirror::behind`).
                if Arc::ptr_eq(&m.edits, &before) {
                    m.behind = false;
                }
                m.edits = Arc::new(s.edits().with_aliases_from(&m.edits));
                m.version += 1;
                (relinked, breaks, Some(m.version))
            }
            None => (Err(DebugError::Ended), false, None),
        });
        Done::OnWorker(Box::new(move |st| {
            if let (true, Some(seen)) = (breaks, took)
                && let Some(o) = st.debug.open.get_mut(&id)
            {
                o.breaks_seen = version;
                o.edits_seen = seen;
            }
            let relinked = relinked.map_err(|e| session_error(id, done, &snaps, e))?;
            let mut v = redefined_json(&st.cb, &r, &edits, relinked, done || ended);
            if let Some(c) = commit {
                match commit_redefinition(st, id, c) {
                    Ok(u) => v["commit"] = u,
                    Err(ds) => v["commit_refused"] = json!(ds),
                }
            }
            Ok(v)
        }))
    }))
}

/// What a redefinition's reply says of it, kept from `redefine_prepare` (the `Redefinition`
/// itself moves into the session's edits).
struct Redefined {
    /// The name as given, in full.
    name: String,
    /// The member the session's calls go to now: the new code (or the stored member, when the
    /// source is the stored code again), or the original member when its redirect is
    /// `removed`.
    member: (Hash, u32),
    /// Every current name bound to the old member.
    names: Vec<String>,
    /// The (unchanged) type, as `typeof` prints it.
    type_text: String,
    /// The session runs the original member again: its redirect is removed (or there was
    /// none).
    removed: bool,
    /// What the new edits did to the redefined member's breakpoints in this session (B11).
    breakpoints: Vec<Retarget>,
}

/// A `debug_redefine`'s commit (A19, B12): the `update` to run once the session has taken the
/// redefinition, and the image generation the redefinition was checked at.
struct Commit {
    update: UpdateParams,
    generation: u64,
}

/// A prepared `debug_redefine`: the session's cell and edits mirror, its edits with the
/// redefinition, what the reply says of it, the session's snapshots' names (for
/// `debug.ended`), the breakpoints it gets with the new edits, and the commit, if asked.
type RedefineRun = (
    Arc<Cell>,
    Arc<Mutex<Mirror>>,
    Arc<Edits>,
    Redefined,
    Vec<String>,
    Vec<BreakSpec>,
    Option<Commit>,
);

/// `debug_redefine` on the worker: the open, idle session `p.session`, the new source checked
/// at the old type, the session's edits with it lowered, and the session's breakpoints
/// retargeted for them (B13 steps 1–4, B11).
fn redefine_prepare(
    st: &mut State,
    p: DebugRedefineParams,
) -> Result<RedefineRun, Vec<Diagnostic>> {
    bounded("name", &p.name)?;
    bounded("source", &p.source)?;
    st.breaks.refresh(&st.cb, st.generation);
    let State {
        cb,
        cache,
        debug,
        breaks,
        generation,
        redact,
        ..
    } = st;
    let cell = debug.idle_cell(p.session, *generation, redact)?;
    let o = debug.open.get(&p.session).expect("idle_cell found it");
    let cx = cb.eval_context().map_err(one)?;
    let r = cb.debug_redefinition(&cx, &p.name, &p.source)?;
    let old = o.edits();
    // The chain the redefinition continues (B13 step 3), as the edits before any alias this
    // call's commit adds.
    let original = old.original(r.old);
    let target = if r.same_as_stored { r.old } else { r.new };
    let commit = (p.commit == Some(true)).then(|| Commit {
        update: UpdateParams {
            name: r.name.clone(),
            // As given: `update` resolves a relative name itself.
            source: p.source,
            // A commit is never a dry run.
            dry_run: false,
            // The reply is shortened as `debug_redefine`'s `full_hashes` asks.
            full_hashes: None,
        },
        generation: *generation,
    });
    let mut redefined = Redefined {
        name: r.name.clone(),
        member: target,
        names: r.names.clone(),
        type_text: r.type_text.clone(),
        removed: false,
        breakpoints: Vec::new(),
    };
    let edits = old.redefine(cb, &cx, r, &o.config, cache)?;
    // Removed when no redirect from the chain's original is left: back to the code the
    // session started with, whether or not that is the stored code now (after a commit, it
    // is not).
    if !edits.redirects().iter().any(|i| i.from == original) {
        redefined.removed = true;
        redefined.member = original;
    }
    let (specs, mut retargets) = breaks.session_specs(cb, &cx, &edits);
    retargets.retain(|t| t.from() == original);
    redefined.breakpoints = retargets;
    let snaps = o.snapshots.names();
    Ok((
        cell,
        o.edits.clone(),
        Arc::new(edits),
        redefined,
        snaps,
        specs,
        commit,
    ))
}

/// Runs a redefinition's commit (A19, B12) after session `id` took it: the normal `update`,
/// keeping this session (at the new generation) and making every other one stale. Each term
/// it moved is recorded as continuing the original its old member continues, in the session's
/// edits and their mirror, so the breakpoints the registry moves onto the committed members
/// still resolve in the session's code (B11), a later redefine by the name continues the
/// session's chain, and code that names a committed member runs the session's code for it
/// (`Edits::with_aliases`). The update's own diagnostics if it is refused, which changes nothing:
/// the redirect stays session-only. `debug.stale` if the codebase changed since the
/// redefinition was checked (the session is then stale too). It runs even when the session
/// was ended (or evicted) while it took the redefinition: the update was asked for, and there
/// is just no session left to keep.
fn commit_redefinition(st: &mut State, id: u64, c: Commit) -> Result<Value, Vec<Diagnostic>> {
    if st.generation != c.generation {
        return Err(diag(
            "debug.stale",
            "the codebase changed while the redefinition ran; nothing was committed",
            "`update` the definition to keep the change",
        ));
    }
    let report = tools::update_report_keeping(st, c.update, Some(id))?;
    let moved: Vec<((Hash, u32), (Hash, u32))> = report
        .updated
        .moved
        .iter()
        .filter(|m| m.kind == Kind::Term)
        .filter_map(|m| {
            let old = m.old.as_ref()?;
            Some(((m.new.hash, m.new.idx), (old.hash, old.idx)))
        })
        .collect();
    if let Some(o) = st.debug.open.get(&id) {
        let aliased = {
            let mut m = lock(&o.edits);
            m.edits = Arc::new(m.edits.with_aliases(&moved));
            // The session's next step gets breakpoints for the aliases.
            m.version += 1;
            m.behind = true;
            m.edits.clone()
        };
        // The aliases relink the program (`Edits::with_aliases`): the session hands its paused
        // run over to it, as a redefine does, so the run, and the conditions typed against
        // it, reach the session's code through a committed member too (a run that can't
        // continue just keeps the edits). An idle cell's session is held by no one (only the
        // worker marks a cell busy). A busy one is running a call pipelined after this one;
        // it takes the mirror's edits at its next step, rewind or redefine (`Mirror::behind`),
        // and meanwhile evals and watches are lowered on the mirror's program.
        if !o.cell.is_busy()
            && let Some(s) = o.cell.lock().as_mut()
        {
            // A run whose new thread fails to start has ended, as its next call says.
            let _ = s.redefine(aliased);
            lock(&o.edits).behind = false;
        }
    }
    Ok(tools::update_json(&report))
}

/// A member as `debug_redefine` prints it: `#` and its group's shortest unambiguous hash
/// prefix (`Codebase::short_hash`, as tools print hashes, A1 T9), then `:INDEX` for a member of
/// a recursive group other than its first (as tools print a member `HASH:N`). A session's new
/// code is not stored: its prefix is one no stored member shares.
fn member_text(cb: &Codebase, (h, i): (Hash, u32)) -> String {
    let short = cb.short_hash(&h).unwrap_or_else(|_| h.short());
    match i {
        0 => format!("#{short}"),
        i => format!("#{short}:{i}"),
    }
}

/// A session's active redirects, as `debug_redefine` and `debug_breaks {session}` list them
/// (A22 f).
fn redirects_json(cb: &Codebase, edits: &Edits) -> Value {
    edits
        .redirects()
        .iter()
        .map(|RedirectInfo { name, from, to }| {
            json!({ "name": name, "from": member_text(cb, *from), "to": member_text(cb, *to) })
        })
        .collect()
}

/// `debug_redefine`'s reply (A22 a): the redefinition, the session's redirects after it, and
/// whether the paused run took it at once (with its stop's location). `ended`: the session's
/// program has ended, or the session was ended meanwhile, so nothing is live there.
fn redefined_json(
    cb: &Codebase,
    r: &Redefined,
    edits: &Edits,
    relinked: Relinked,
    ended: bool,
) -> Value {
    let redirects = redirects_json(cb, edits);
    let mut v = json!({
        "name": r.name,
        "hash": member_text(cb, r.member),
        "names": r.names,
        "type": r.type_text,
        "redirects": redirects,
        "live": relinked.live && !ended,
    });
    if !r.breakpoints.is_empty() {
        let (mut moved, mut orphaned) = (Vec::new(), Vec::new());
        for t in &r.breakpoints {
            match t {
                Retarget::Moved { id, .. } => moved.push(json!(id)),
                Retarget::Orphaned { id, why, .. } => {
                    orphaned.push(json!({ "id": id, "why": why }))
                }
            }
        }
        v["breakpoints"] = json!({ "moved": moved, "orphaned": orphaned });
    }
    if r.removed {
        v["removed"] = json!(true);
    }
    if ended {
        v["ended"] = json!(true);
    } else if let Some(report) = relinked.report {
        let stop = report_json(report, false);
        if !stop["location"].is_null() {
            v["location"] = stop["location"].clone();
        }
    }
    v
}

/// Ends the session. A session the codebase changed under ends here too, without an error. A
/// busy one is interrupted, and its in-flight call ends it and replies `"ended": true`.
pub fn end(st: &mut State, p: DebugSessionParams) -> Reply {
    st.debug.retire_cancelled_starts();
    st.debug.tidy(p.session);
    if let Some(o) = st.debug.open.get(&p.session) {
        st.redact = Some(o.env_read.clone());
        st.debug.retire(p.session, ENDED);
    } else {
        // A session `tidy` already retired (its program finished) has no flag left, so this
        // call is not redacted. That is harmless: `get` on it always fails with
        // `debug.ended`, and an error is logged as its codes only.
        st.debug.get(p.session, st.generation)?;
    }
    Ok(json!({ "ended": true }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_watch_stop_says_why_a_write_was_not_compared() {
        let report = |change, old: Option<&str>| Report {
            stop: Stop::Watched {
                watch: 1,
                target: "r".into(),
                index: None,
                old: old.map(str::to_string),
                new: "1".into(),
                change,
                location: Location {
                    task: 0,
                    spawned_in: None,
                    name: "f".into(),
                    path: None,
                    text: None,
                },
            },
            stdout: String::new(),
            stderr: String::new(),
            last: false,
            interrupted: false,
            notes: vec![],
            breakpoint: None,
        };
        let watch = |change, old| report_json(report(change, old), false)["watch"].clone();
        for (change, old) in [(Change::Changed, Some("0")), (Change::Pushed, None)] {
            let w = watch(change, old);
            assert!(w.get("compared").is_none() && w.get("why").is_none(), "{w}");
        }
        assert!(watch(Change::Pushed, None).get("old").is_none());
        for (change, why) in [
            (Change::NoEq, "no eq"),
            (Change::TooLarge, "too large to compare"),
        ] {
            let w = watch(change, Some("0"));
            assert_eq!((&w["compared"], &w["why"]), (&json!(false), &json!(why)));
        }
    }

    /// A frame of `def` whose locals `locals` have the variables `vars`.
    fn poly(vars: &[&str], locals: &[&str]) -> Polymorphic {
        Polymorphic {
            def: "k".into(),
            vars: vars.iter().map(|v| v.to_string()).collect(),
            locals: locals.iter().map(|l| l.to_string()).collect(),
        }
    }

    #[test]
    fn a_hint_says_why_each_local_s_value_does_not_show_its_variables() {
        // Several variables agree in number.
        let printed = [("xs".to_string(), "(N)".to_string())];
        let shapes = [(
            "xs".to_string(),
            Shape::Ctor {
                ty: "L".to_string(),
                index: 0,
                fields: vec![],
            },
        )];
        let hint = polymorphic_hint(&poly(&["a", "b"], &["xs"]), &printed, &shapes);
        assert!(
            hint.contains("`xs` holds `(N)`, which doesn't show what `a`, `b` are;"),
            "{hint}"
        );
        let hint = polymorphic_hint(&poly(&["a"], &["xs"]), &printed, &shapes);
        assert!(
            hint.contains("`xs` holds `(N)`, which doesn't show what `a` is;"),
            "{hint}"
        );
        // A runtime object.
        let printed = [("t".to_string(), "<task>".to_string())];
        let shapes = [("t".to_string(), Shape::Opaque(Opacity::Object))];
        let hint = polymorphic_hint(&poly(&["a"], &["t"]), &printed, &shapes);
        assert!(
            hint.contains(
                "`t` holds a runtime object (a task, channel or code), and its type can't be \
                 read from its value;"
            ),
            "{hint}"
        );
    }

    #[test]
    fn a_hint_with_no_local_says_no_value_shows_the_variable() {
        let hint = polymorphic_hint(&poly(&["a"], &[]), &[], &[]);
        assert_eq!(
            hint,
            "`a` is a type variable of `k` that no local's value here shows, so it stays a type \
             variable and a value of that type can't be used at a concrete type; read values \
             with `debug_frames`, or break in a caller where the type is concrete"
        );
        let hint = polymorphic_hint(&poly(&["a", "b"], &[]), &[], &[]);
        assert!(
            hint.starts_with(
                "`a`, `b` are type variables of `k` that no local's value here shows, so they \
                 stay type variables and values of those types can't be used at a concrete type;"
            ),
            "{hint}"
        );
        assert!(!hint.contains("every instance"), "{hint}");
    }

    #[test]
    fn a_hint_says_a_moved_local_was_moved() {
        let printed = [("xs".to_string(), "<moved>".to_string())];
        let shapes = [("xs".to_string(), Shape::Opaque(Opacity::Unknown))];
        let hint = polymorphic_hint(&poly(&["a"], &["xs"]), &printed, &shapes);
        assert!(
            hint.contains("`xs` was moved or freed, so its value can't be read here;"),
            "{hint}"
        );
        // A value too large to print is not said to be moved.
        let printed = [("xs".to_string(), "…".to_string())];
        let hint = polymorphic_hint(&poly(&["a"], &["xs"]), &printed, &shapes);
        assert!(hint.contains("`xs`'s value can't be read here;"), "{hint}");
    }

    #[test]
    fn a_successful_eval_in_a_session_ended_meanwhile_says_ended() {
        let ok = || Ok(json!({ "value": "1", "type": "Int", "effects": [] }));
        let v = eval_reply(7, ok(), false, true).unwrap();
        assert_eq!(v["ended"], true, "{v}");
        assert_eq!(v["value"], "1");
        let v = eval_reply(7, ok(), false, false).unwrap();
        assert!(v.get("ended").is_none(), "{v}");
    }

    #[test]
    fn a_halted_eval_in_a_session_ended_meanwhile_says_why() {
        let cancelled = Diagnostic::new("eval.cancelled", "cancelled");
        let ds = eval_reply(
            7,
            Err(DebugError::Diagnostics(vec![cancelled])),
            false,
            true,
        )
        .unwrap_err();
        assert_eq!(ds[0].code, "eval.cancelled");
        assert_eq!(ds[0].message, "the session was ended while this ran");
    }

    /// No edits, on a program of the expression `0` in an empty image.
    fn no_edits() -> Arc<Edits> {
        let cb = Codebase::open_in_memory().unwrap();
        let cx = cb.eval_context().unwrap();
        let (d, e) = parse_eval("0").unwrap();
        let e = cx.resolve_expr(&d, &e).unwrap();
        let def = cx.convert(&cx.check_expr(&e).unwrap()).unwrap();
        let config = Config::default();
        let prog = prepare(
            &cb,
            &cx,
            &def,
            Phase::Eval,
            &config,
            &mut Budget::new(&config),
            &mut CapturedIo::with_limit(0),
            &mut Default::default(),
        )
        .unwrap();
        let maps = Maps::build(&cb, &prog, None);
        Arc::new(Edits::new(Arc::new(prog), Arc::new(maps)))
    }

    /// Registers a session as `start` does: its cell busy with the start's run, so `add`'s
    /// `tidy` keeps it (a cell with no `Session` that is not busy counts as ended). Dropping the
    /// `Running` is the run finishing.
    fn add_started(s: &mut Sessions, start_halt: Option<Halt>) -> (u64, Running) {
        let o = Open {
            cell: Cell::new(),
            generation: 0,
            tick: 0,
            used: Instant::now(),
            entry: None,
            config: Config::default(),
            env_read: Arc::new(AtomicBool::new(false)),
            start_halt,
            breaks_seen: 0,
            snapshots: Snapshots::new(),
            log: Arc::default(),
            diverged: Arc::new(AtomicBool::new(false)),
            edits: mirror(no_edits()),
            edits_seen: 0,
            freed: false,
        };
        let running = Running::claim(&o.cell).expect("a new cell is idle");
        (s.add(o), running)
    }

    #[test]
    fn a_start_cancelled_after_its_reply_is_retired_at_the_next_call() {
        let mut s = Sessions::default();
        let h = Halt::new();
        let (id, run) = add_started(&mut s, Some(h.clone()));
        drop(run);
        // The cancellation lands after the run's check: the reply was dropped.
        h.request();
        let e = s.get(id, 0).err().expect("retired");
        assert_eq!(e[0].code, "debug.ended");
        assert!(e[0].message.contains("was cancelled"), "{}", e[0].message);
        assert!(!s.open.contains_key(&id));
    }

    #[test]
    fn a_used_session_forgets_its_start_halt() {
        let mut s = Sessions::default();
        let h = Halt::new();
        let (id, run) = add_started(&mut s, Some(h.clone()));
        assert!(s.get(id, 0).is_ok());
        drop(run);
        // The client used the id, so it had the reply; a late request changes nothing.
        h.request();
        s.retire_cancelled_starts();
        assert!(s.open.contains_key(&id));
    }

    #[test]
    fn make_room_retires_cancelled_starts_first() {
        let mut s = Sessions::default();
        let h = Halt::new();
        let (id, run) = add_started(&mut s, Some(h.clone()));
        drop(run);
        h.request();
        s.make_room();
        assert!(!s.open.contains_key(&id));
        // Retired as cancelled, not as finished, though it has no program either.
        let e = s.get(id, 0).err().expect("retired");
        assert!(e[0].message.contains("was cancelled"), "{}", e[0].message);
    }

    #[test]
    fn a_busy_start_is_left_to_retire_itself() {
        let mut s = Sessions::default();
        let h = Halt::new();
        let (id, _run) = add_started(&mut s, Some(h.clone()));
        // Requested while its run is in flight: the start sees it and retires the session.
        h.request();
        s.retire_cancelled_starts();
        assert!(s.open.contains_key(&id));
    }

    /// A commit keeps its session (D2c B12): `free_stale(keep)` frees the others, and
    /// `move_to` moves the kept one to the new generation. A session already stale (started at
    /// an older generation, or freed) is not moved.
    #[test]
    fn a_commit_keeps_only_its_current_session() {
        let mut s = Sessions::default();
        let (kept, _a) = add_started(&mut s, None);
        let (other, _b) = add_started(&mut s, None);
        let (old, _c) = add_started(&mut s, None);
        s.open.get_mut(&old).unwrap().generation = 0;
        for id in [kept, other] {
            s.open.get_mut(&id).unwrap().generation = 1;
        }
        s.free_stale(Some(kept));
        s.move_to(kept, 1, 2);
        s.move_to(old, 1, 2);
        assert_eq!(s.open[&kept].generation, 2);
        assert_eq!(s.open[&old].generation, 0);
        assert!(s.get(kept, 2).is_ok());
        assert_eq!(s.get(other, 2).err().expect("stale")[0].code, "debug.stale");
        assert_eq!(s.get(old, 2).err().expect("stale")[0].code, "debug.stale");
        // A session freed as stale stays stale, even at the generation it was moved from.
        let (freed, _d) = add_started(&mut s, None);
        let o = s.open.get_mut(&freed).unwrap();
        (o.generation, o.freed) = (2, true);
        s.move_to(freed, 2, 3);
        assert_eq!(s.open[&freed].generation, 2);
    }
}
