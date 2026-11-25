//! The debug session tools (debugger spec §3): a registry of paused sessions on the worker, and
//! the `debug_*` tools over it. A session runs on its own thread (`alang_interp::debug`); the
//! registry keeps at most [`MAX_SESSIONS`] open, ends the least recently used one to make room,
//! and refuses a session the image has changed under (`debug.stale`, A20).

use std::collections::{BTreeMap, VecDeque};
use std::sync::Arc;
use std::time::{Duration, Instant};

use alang_interp::debug::{
    DebugError, IDLE, Location, Maps, Mode, Report, Session, Start, Stop, TaskFrames,
};
use alang_interp::{Budget, CapturedIo, Config, Phase, prepare, prepare_extension};
use alang_store::{HDef, ProbeAt};
use alang_syntax::{Diagnostic, parse_eval};
use alang_types::check_expr;
use serde_json::{Value, json};

use crate::tools::{
    DebugBreakParams, DebugEvalParams, DebugSessionParams, DebugStartParams, DebugStepParams,
    StepMode, bounded, one,
};
use crate::worker::{Reply, State};

/// The most sessions open at once (A12); starting another ends the least recently used.
pub const MAX_SESSIONS: usize = 4;
/// How many ended ids are remembered, so calls on them get `debug.ended`, not
/// `debug.no_session`.
const REMEMBERED: usize = 64;
/// The largest `max_steps` a session may ask for.
pub const MAX_STEPS: u64 = 1_000_000_000;
/// The largest `timeout_ms` a session may ask for (running time; paused time does not count).
pub const MAX_TIMEOUT_MS: u64 = 60_000;

/// The open debug sessions, by id.
#[derive(Default)]
pub struct Sessions {
    /// The last id handed out (ids start at 1).
    next: u64,
    open: BTreeMap<u64, Open>,
    /// Ids that ended recently, oldest first.
    ended: VecDeque<u64>,
}

struct Open {
    session: Session,
    /// The image generation the session was started at.
    generation: u64,
    used: Instant,
    /// The evaluated expression (source and HIR), for typing `debug_eval` in its frames; None
    /// for a replay, whose entry is the check harness.
    entry: Option<(String, HDef)>,
    config: Config,
}

fn diag(code: &str, message: impl Into<String>, hint: &str) -> Vec<Diagnostic> {
    one(Diagnostic::new(code, message).hint(hint))
}

fn ended(id: u64) -> Vec<Diagnostic> {
    diag(
        "debug.ended",
        format!("debug session {id} has ended"),
        "start a new one with `debug_start`",
    )
}

impl Sessions {
    fn remember(&mut self, id: u64) {
        self.ended.push_back(id);
        while self.ended.len() > REMEMBERED {
            self.ended.pop_front();
        }
    }

    /// Ends session `id` (if open) and remembers that it ended.
    fn retire(&mut self, id: u64) {
        if let Some(mut o) = self.open.remove(&id) {
            o.session.end();
            self.remember(id);
        }
    }

    /// Registers a new session and returns its id, making room first.
    fn add(&mut self, o: Open) -> u64 {
        self.next += 1;
        let id = self.next;
        if o.session.is_ended() {
            self.remember(id);
            return id;
        }
        // Sessions idle past the timeout have ended on their own.
        let idle: Vec<u64> = self
            .open
            .iter()
            .filter(|(_, o)| o.session.is_ended() || o.used.elapsed() >= IDLE)
            .map(|(id, _)| *id)
            .collect();
        for id in idle {
            self.retire(id);
        }
        while self.open.len() >= MAX_SESSIONS {
            let lru = self
                .open
                .iter()
                .min_by_key(|(_, o)| o.used)
                .map(|(id, _)| *id);
            match lru {
                Some(id) => self.retire(id),
                None => break,
            }
        }
        self.open.insert(id, o);
        id
    }

    /// The open session `id`, marked used: `debug.stale` (and ended) if the image changed
    /// since it started, `debug.ended` if it ended, `debug.no_session` if it never existed.
    fn get(&mut self, id: u64, generation: u64) -> Result<&mut Open, Vec<Diagnostic>> {
        match self.open.get(&id) {
            Some(o) if o.generation != generation => {
                self.retire(id);
                Err(diag(
                    "debug.stale",
                    format!("the codebase changed since debug session {id} started; it has ended"),
                    "start a new session with `debug_start`",
                ))
            }
            Some(_) => {
                let o = self.open.get_mut(&id).expect("just found");
                o.used = Instant::now();
                Ok(o)
            }
            None if self.ended.contains(&id) => Err(ended(id)),
            None => Err(diag(
                "debug.no_session",
                format!("there is no debug session {id}"),
                "`debug_start` returns a session id",
            )),
        }
    }

    /// Forgets session `id` if its program has ended (its thread is gone).
    fn tidy(&mut self, id: u64) {
        if self.open.get(&id).is_some_and(|o| o.session.is_ended()) {
            self.retire(id);
        }
    }
}

/// A session error as diagnostics (A17).
fn debug_error(id: u64, e: DebugError) -> Vec<Diagnostic> {
    match e {
        DebugError::Ended => ended(id),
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

/// A stop as the tools report it; `ended`: the session can no longer be used at all.
fn report_json(r: Report, ended: bool) -> Value {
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
    };
    if !r.stdout.is_empty() {
        v["stdout"] = json!(r.stdout);
    }
    if !r.stderr.is_empty() {
        v["stderr"] = json!(r.stderr);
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

/// The session limits: eval's defaults, clamped (A12).
fn limits(p: &DebugStartParams, mut config: Config) -> Config {
    let d = Config::default();
    config.max_steps = p.max_steps.unwrap_or(d.max_steps).clamp(1, MAX_STEPS);
    let ms = p
        .timeout_ms
        .unwrap_or(d.timeout.as_millis() as u64)
        .clamp(1, MAX_TIMEOUT_MS);
    config.timeout = Duration::from_millis(ms);
    config
}

pub fn start(st: &mut State, p: DebugStartParams) -> Reply {
    let (prog, maps, config, args, hold, entry, (spliced_out, spliced_err)) = match (
        &p.expr, &p.replay,
    ) {
        (Some(expr), None) => {
            bounded("expr", expr)?;
            let config = limits(&p, Config::default());
            let (d, e) = parse_eval(expr).map_err(one)?;
            let cx = st.cb.eval_context().map_err(one)?;
            let e = cx.resolve_expr(&d, &e)?;
            let checked = check_expr(cx.env(), &e)?;
            let def = cx.convert(&checked).map_err(one)?;
            // Splices expand as eval's do; what they print comes first in the output.
            let mut captured = CapturedIo::with_limit(config.max_stdout);
            let prog = prepare(
                &st.cb,
                &cx,
                &def,
                Phase::Eval,
                &config,
                &mut Budget::new(&config),
                &mut captured,
                &mut st.cache,
            )?;
            let maps = Maps::build(&st.cb, &prog, Some((expr, &def)));
            let err = captured.take_stderr();
            let out = captured.into_text();
            (
                Arc::new(prog),
                maps,
                config,
                None,
                false,
                Some((expr.clone(), def)),
                (out, err),
            )
        }
        (None, Some(r)) => {
            let replay = alang_check::replay(&st.cb, &r.property, r.implementation.as_deref())?;
            // The trial's limits, but eval's budget (the replay is paused, not a trial).
            let config = limits(&p, replay.config.clone());
            let maps = Maps::build(&st.cb, &replay.prog, None);
            (
                replay.prog.clone(),
                maps,
                config,
                Some(replay.args_builder()),
                !replay.args.is_empty(),
                None,
                (String::new(), String::new()),
            )
        }
        _ => {
            return Err(diag(
                "mcp.bad_params",
                "`debug_start` takes exactly one of `expr` and `replay`",
                "pass `expr` to run an expression, or `replay: {property}` to replay a failing check",
            ));
        }
    };
    let (session, mut report) = Session::start(Start {
        prog,
        maps: Arc::new(maps),
        config: config.clone(),
        args,
        hold,
        idle: IDLE,
    });
    report.stdout.insert_str(0, &spliced_out);
    report.stderr.insert_str(0, &spliced_err);
    let done = session.is_ended();
    let id = st.debug.add(Open {
        session,
        generation: st.generation,
        used: Instant::now(),
        entry,
        config: config.clone(),
    });
    let mut out = report_json(report, done);
    out["session"] = json!(id);
    out["limits"] = json!({
        "max_steps": config.max_steps,
        "timeout_ms": config.timeout.as_millis() as u64,
    });
    Ok(out)
}

pub fn step(st: &mut State, p: DebugStepParams) -> Reply {
    let mode = match p.mode {
        StepMode::Step => Mode::Step,
        StepMode::Next => Mode::Next,
        StepMode::Finish => Mode::Finish,
        StepMode::Continue => Mode::Continue,
    };
    let o = st.debug.get(p.session, st.generation)?;
    let r = o.session.step(mode);
    let done = o.session.is_ended();
    st.debug.tidy(p.session);
    Ok(report_json(r.map_err(|e| debug_error(p.session, e))?, done))
}

pub fn set_break(st: &mut State, p: DebugBreakParams) -> Reply {
    let o = st.debug.get(p.session, st.generation)?;
    let cx = st.cb.eval_context().map_err(one)?;
    let member = cx.resolver().term(&p.name).ok_or_else(|| {
        diag(
            "store.not_found",
            format!("no definition is named `{}`", p.name),
            "breakpoints take a definition's current full name, as `view` does",
        )
    })?;
    let enable = p.enable.unwrap_or(true);
    let r = o.session.set_break(member, enable);
    st.debug.tidy(p.session);
    let reachable = r.map_err(|e| debug_error(p.session, e))?;
    Ok(json!({ "name": p.name, "enabled": enable, "reachable": reachable }))
}

pub fn frames(st: &mut State, p: DebugSessionParams) -> Reply {
    let o = st.debug.get(p.session, st.generation)?;
    let r = o.session.frames();
    st.debug.tidy(p.session);
    Ok(frames_json(&r.map_err(|e| debug_error(p.session, e))?))
}

pub fn eval(st: &mut State, p: DebugEvalParams) -> Reply {
    bounded("expr", &p.expr)?;
    let State {
        cb,
        cache,
        debug,
        generation,
        ..
    } = st;
    let id = p.session;
    let o = debug.get(id, *generation)?;
    let r = (|| {
        let site = o
            .session
            .frame_site(p.task, p.frame)
            .map_err(|e| debug_error(id, e))?;
        let at = match (site.member, &o.entry) {
            (Some((h, i)), _) => ProbeAt::Member(h, i),
            (None, Some((src, def))) => ProbeAt::Entry(src, def),
            (None, None) => {
                return Err(diag(
                    "mcp.bad_params",
                    format!(
                        "frame {} is the check harness, which has no source",
                        p.frame
                    ),
                    "evaluate in a frame of the property or what it calls",
                ));
            }
        };
        let cx = cb.eval_context().map_err(one)?;
        let probe = cb.debug_probe(&cx, at, site.node, &p.expr)?;
        let base = o.session.program().clone();
        let ext = prepare_extension(
            cb,
            &cx,
            &base,
            &probe.def,
            &o.config,
            &mut Budget::new(&o.config),
            &mut CapturedIo::default(),
            cache,
        )?;
        let value = o
            .session
            .eval(site, ext, probe.scope)
            .map_err(|e| debug_error(id, e))?;
        Ok(json!({
            "value": value,
            "type": probe.type_text,
            "effects": probe.effects.names(),
        }))
    })();
    debug.tidy(id);
    r
}

pub fn end(st: &mut State, p: DebugSessionParams) -> Reply {
    st.debug.get(p.session, st.generation)?;
    st.debug.retire(p.session);
    Ok(json!({ "ended": true }))
}
