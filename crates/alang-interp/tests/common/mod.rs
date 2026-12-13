//! Helpers shared by the debug session tests.
#![allow(dead_code)]

use std::sync::Arc;
use std::time::Duration;

use alang_interp::debug::*;
use alang_interp::*;
use alang_store::{Codebase, HDef, ProbeAt};
use alang_syntax::Diagnostic;

/// The evaluated expression a session runs: its source and HIR.
pub type Entry = (String, HDef);

/// How a test session runs: its run limits, idle timeout, pool gate and interrupt.
#[derive(Clone)]
pub struct Opts {
    pub config: Config,
    pub idle: Duration,
    pub slots: Option<Slots>,
    pub interrupt: Halt,
}

impl Default for Opts {
    /// Limits no test reaches (`long()`), the real idle timeout, no pool gate.
    fn default() -> Opts {
        Opts {
            config: long(),
            idle: IDLE,
            slots: None,
            interrupt: Halt::new(),
        }
    }
}

/// `Opts` with these run limits.
pub fn with_config(config: Config) -> Opts {
    Opts {
        config,
        ..Opts::default()
    }
}

/// A session over `expr` in a codebase with `defs`.
pub fn session(defs: &str, expr: &str) -> (Session, Report) {
    let (_, s, r, _) = session_cb(defs, expr);
    (s, r)
}

/// `session`, also returning the codebase and the entry.
pub fn session_cb(defs: &str, expr: &str) -> (Codebase, Session, Report, Entry) {
    session_opts(defs, expr, Opts::default())
}

/// `session_cb` with its own run limits and idle timeout.
pub fn session_opts(defs: &str, expr: &str, opts: Opts) -> (Codebase, Session, Report, Entry) {
    session_in(codebase(defs), expr, opts)
}

/// The default run limits with a timeout no test reaches.
pub fn long() -> Config {
    Config {
        timeout: Duration::from_secs(300),
        ..Config::default()
    }
}

pub fn codebase(defs: &str) -> Codebase {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(defs).unwrap();
    cb
}

/// A session over `expr` in `cb`.
pub fn session_in(cb: Codebase, expr: &str, opts: Opts) -> (Codebase, Session, Report, Entry) {
    session_applied(cb, expr, opts, None, false)
}

/// `session_in`, applying the entry's value to the arguments `args` builds (a replay), not
/// pausing until the last is applied if `hold`.
pub fn session_applied(
    cb: Codebase,
    expr: &str,
    opts: Opts,
    args: Option<Args>,
    hold: bool,
) -> (Codebase, Session, Report, Entry) {
    let Opts {
        config,
        idle,
        slots,
        interrupt,
    } = opts;
    let cx = cb.eval_context().unwrap();
    let (d, e) = alang_syntax::parse_eval(expr).unwrap();
    let e = cx.resolve_expr(&d, &e).unwrap();
    let def = cx
        .convert(&alang_types::check_expr(cx.env(), &e).unwrap())
        .unwrap();
    let prog = prepare(
        &cb,
        &cx,
        &def,
        Phase::Eval,
        &config,
        &mut Budget::new(&config),
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    )
    .unwrap();
    let maps = Maps::build(&cb, &prog, Some((expr, &def)));
    drop(cx);
    let (s, r) = Session::start(Start {
        prog: Arc::new(prog),
        maps: Arc::new(maps),
        config,
        args,
        hold,
        idle,
        slots,
        interrupt,
        breaks: Vec::new(),
        log: Default::default(),
    });
    (cb, s, r, (expr.to_string(), def))
}

pub fn at(r: &Report) -> String {
    match &r.stop {
        Stop::Paused(l) => l.render(),
        Stop::Returned { value, location } => format!(
            "returned {} {}",
            value.as_deref().unwrap_or("-"),
            location.render()
        ),
        Stop::Value(v) => format!("value {v}"),
        Stop::Exited(n) => format!("exit {n}"),
        Stop::Fault { code, location, .. } => format!(
            "fault {code} {}",
            location.as_ref().map(|l| l.render()).unwrap_or_default()
        ),
        Stop::Watched {
            watch,
            index,
            old,
            new,
            location,
            ..
        } => format!(
            "watch {watch}{} {} -> {new} {}",
            index.map(|i| format!("[{i}]")).unwrap_or_default(),
            old.as_deref().unwrap_or("-"),
            location.render()
        ),
    }
}

pub fn steps(s: &mut Session, modes: &[Mode]) -> Vec<String> {
    modes.iter().map(|m| at(&s.step(*m).unwrap())).collect()
}

pub fn member(cb: &Codebase, name: &str) -> (alang_store::Hash, u32) {
    cb.eval_context().unwrap().resolver().term(name).unwrap()
}

/// A breakpoint spec for `path` (no condition), as the front ends build one.
pub fn brk(cb: &Codebase, id: u32, path: &str) -> BreakSpec {
    let cx = cb.eval_context().unwrap();
    let t = cb
        .debug_break_at(&cx, path)
        .unwrap_or_else(|d| panic!("{d:#?}"));
    BreakSpec {
        id,
        member: t.member,
        at: t.at,
        node: t.node,
        when: None,
    }
}

/// `brk` with condition `when`.
pub fn brk_when(cb: &Codebase, id: u32, path: &str, when: &str) -> BreakSpec {
    BreakSpec {
        when: Some(when.into()),
        ..brk(cb, id, path)
    }
}

/// The typer the front ends give `step_with`: `compile_condition` on `cb`, for a session
/// without redefinitions (each condition typed in its stored member).
pub fn typer(cb: &Codebase) -> impl FnMut(&TypeRequest) -> Result<Condition, Vec<Diagnostic>> + '_ {
    typer_in(cb, None)
}

/// `typer` for a session with `edits` (D2c B3): a condition on a redefined member is typed in
/// its new code.
pub fn typer_for(
    cb: &Codebase,
    edits: Arc<Edits>,
) -> impl FnMut(&TypeRequest) -> Result<Condition, Vec<Diagnostic>> + '_ {
    typer_in(cb, Some(edits))
}

/// `typer_for`, or with no edits `typer`.
fn typer_in(
    cb: &Codebase,
    edits: Option<Arc<Edits>>,
) -> impl FnMut(&TypeRequest) -> Result<Condition, Vec<Diagnostic>> + '_ {
    move |req| {
        let cx = cb.eval_context().map_err(|d| vec![d])?;
        let cfg = Config::default();
        let at = match &edits {
            Some(e) => e.member_at(req.member),
            None => ProbeAt::Member(req.member.0, req.member.1),
        };
        compile_condition(cb, &cx, at, req, &cfg, &mut Expansions::default())
    }
}

/// Evaluates `expr` in frame `frame` (from the innermost) of the paused task, the way the
/// front ends do: probe where the session's edits say the frame's code is, extend the
/// session's program, run in the paused heap.
pub fn eval_at(
    cb: &Codebase,
    entry: &Entry,
    s: &mut Session,
    frame: usize,
    expr: &str,
) -> Result<String, DebugError> {
    let site = s.frame_site(None, frame)?;
    let cx = cb.eval_context().unwrap();
    let edits = s.edits();
    let at = edits.probe_at(site.member, (&entry.0, &entry.1));
    let held = cx.name_shapes(s.frame_shapes(site)?);
    let probe = cb
        .debug_probe_held(&cx, at, site.node, expr, &held)
        .map_err(DebugError::Diagnostics)?;
    let cfg = Config::default();
    let ext = prepare_extension(
        cb,
        &cx,
        s.program(),
        &probe.def,
        &cfg,
        &mut Budget::new(&cfg),
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    )
    .map_err(DebugError::Diagnostics)?;
    s.eval(site, ext, probe.scope, Halt::new())
}

/// Watches what `expr` gives in frame `frame` of `task` (default: the paused one), the way the
/// front ends do: probe (where the session's edits say), `compile_watch`, `Session::watch`,
/// labelled `expr`.
pub fn watch_in(
    cb: &Codebase,
    entry: &Entry,
    s: &mut Session,
    task: Option<u32>,
    frame: usize,
    expr: &str,
    index: Option<usize>,
) -> Result<WatchInfo, DebugError> {
    let site = s.frame_site(task, frame)?;
    let cx = cb.eval_context().unwrap();
    let edits = s.edits();
    let at = edits.probe_at(site.member, (&entry.0, &entry.1));
    let held = cx.name_shapes(s.frame_shapes(site)?);
    let w = compile_watch(
        cb,
        &cx,
        at,
        site.node,
        expr,
        &held,
        index,
        s.program(),
        &Config::default(),
        &mut Expansions::default(),
    )
    .map_err(DebugError::Diagnostics)?;
    s.watch(site, w, expr.to_string(), Halt::new())
}

/// `watch_in` in the paused task.
pub fn watch_at(
    cb: &Codebase,
    entry: &Entry,
    s: &mut Session,
    frame: usize,
    expr: &str,
    index: Option<usize>,
) -> Result<WatchInfo, DebugError> {
    watch_in(cb, entry, s, None, frame, expr, index)
}

/// The longest any wait in a test may take (D2b hygiene): a hung session fails the test
/// instead of hanging the suite.
pub const WAIT: Duration = Duration::from_secs(120);

/// Runs a test body on its own thread, failing if it takes longer than `WAIT`; a panic in it
/// fails the test with its message.
pub fn within<T: Send + 'static>(body: impl FnOnce() -> T + Send + 'static) -> T {
    let (tx, rx) = std::sync::mpsc::channel();
    let t = std::thread::spawn(move || {
        let _ = tx.send(body());
    });
    match rx.recv_timeout(WAIT) {
        Ok(v) => {
            t.join().expect("the body returned");
            v
        }
        Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => match t.join() {
            Err(p) => std::panic::resume_unwind(p),
            Ok(()) => unreachable!("the body sent its value or panicked"),
        },
        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => panic!("the test took over {WAIT:?}"),
    }
}

/// What a fork runs with in the tests: limits no test reaches, the real idle timeout, no pool
/// gate, no breakpoints.
pub fn resume_opts() -> Resume {
    let o = Opts::default();
    Resume {
        config: o.config,
        interrupt: o.interrupt,
        slots: o.slots,
        idle: o.idle,
        breaks: Vec::new(),
    }
}

/// Sets local `name` of the paused frame to `expr`, the way the front ends do: `compile_set`
/// at the frame's site and shapes, then `Session::set_local`. Returns the new value, shown.
pub fn set_local(
    cb: &Codebase,
    entry: &Entry,
    s: &mut Session,
    name: &str,
    expr: &str,
) -> Result<String, DebugError> {
    set_local_with(cb, entry, s, name, expr, Halt::new())
}

/// `set_local`, its probe stopped by `halt` (`eval.cancelled`).
pub fn set_local_with(
    cb: &Codebase,
    entry: &Entry,
    s: &mut Session,
    name: &str,
    expr: &str,
    halt: Halt,
) -> Result<String, DebugError> {
    let mut shown = set_locals(cb, entry, s, &[(name, expr)], halt)?;
    Ok(shown.pop().expect("one value"))
}

/// Sets locals of the paused frame at once, the way the front ends do: each `(name, expr)`
/// typed by `compile_set` at the frame's site and shapes (in its code as the session's edits
/// say), then one `Session::set_locals`.
/// Returns the new values, shown, in order.
pub fn set_locals(
    cb: &Codebase,
    entry: &Entry,
    s: &mut Session,
    sets: &[(&str, &str)],
    halt: Halt,
) -> Result<Vec<String>, DebugError> {
    let site = s.frame_site(None, 0)?;
    let shapes = s.frame_shapes(site)?;
    let cx = cb.eval_context().unwrap();
    let edits = s.edits();
    let at = edits.probe_at(site.member, (&entry.0, &entry.1));
    let mut values = Vec::new();
    for (name, expr) in sets {
        let req = SetRequest {
            site,
            local: name.to_string(),
            expr: expr.to_string(),
            shapes: shapes.clone(),
            prog: s.program().clone(),
            entry: Some(entry.clone()),
        };
        let value = compile_set(
            cb,
            &cx,
            at,
            &req,
            &Config::default(),
            &mut Expansions::default(),
        )
        .map_err(DebugError::Diagnostics)?;
        values.push((name.to_string(), value));
    }
    s.set_locals(site, values, halt)
}

/// Redefines `name` as `src` in session `s`, the way the front ends do (D2c B8): checked by
/// `debug_redefinition`, added to the session's edits, and swapped into its run.
pub fn redefine_in(cb: &Codebase, s: &mut Session, name: &str, src: &str) -> Relinked {
    let cx = cb.eval_context().unwrap();
    let r = cb
        .debug_redefinition(&cx, name, src)
        .unwrap_or_else(|d| panic!("{d:#?}"));
    let edits = s
        .edits()
        .redefine(cb, &cx, r, &Config::default(), &mut Expansions::default())
        .unwrap_or_else(|d| panic!("{d:#?}"));
    s.redefine(Arc::new(edits)).unwrap()
}
