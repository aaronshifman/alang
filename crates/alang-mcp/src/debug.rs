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
    /// Bumped on every use: orders sessions by how recently they were used.
    tick: u64,
    open: BTreeMap<u64, Open>,
    /// Ids that ended recently, oldest first, with why.
    ended: VecDeque<(u64, &'static str)>,
}

struct Open {
    session: Session,
    /// The image generation the session was started at.
    generation: u64,
    /// The registry's tick when the session was last used (least recently used ends first).
    tick: u64,
    /// When it was last used (an idle session's thread ends on its own).
    used: Instant,
    /// The evaluated expression (source and HIR), for typing `debug_eval` in its frames; None
    /// for a replay, whose entry is the check harness.
    entry: Option<(String, HDef)>,
    config: Config,
}

/// Why a session ended, as `debug.ended` says.
const EVICTED: &str = "it was ended to make room for a newer session (at most 4 are open; the least recently used ends)";
const IDLE_END: &str = "it was idle for 10 minutes";
const STALE: &str = "the codebase changed since it started";
const FINISHED: &str = "its program finished";
const ENDED: &str = "it was ended with `debug_end`";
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

impl Sessions {
    /// Ends session `id` (if open) and remembers why.
    fn retire(&mut self, id: u64, why: &'static str) {
        if let Some(mut o) = self.open.remove(&id) {
            o.session.end();
            self.ended.push_back((id, why));
            while self.ended.len() > REMEMBERED {
                self.ended.pop_front();
            }
        }
    }

    /// Makes room for one more session before it starts, so that no more than
    /// [`MAX_SESSIONS`] programs (and their heaps) are ever alive: ends the sessions that have
    /// ended or gone idle, then the least recently used.
    fn make_room(&mut self) {
        let gone: Vec<(u64, &'static str)> = self
            .open
            .iter()
            .filter_map(|(id, o)| {
                if o.session.is_ended() {
                    Some((*id, FINISHED))
                } else if o.used.elapsed() >= IDLE {
                    Some((*id, IDLE_END))
                } else {
                    None
                }
            })
            .collect();
        for (id, why) in gone {
            self.retire(id, why);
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

    /// The open session `id`, marked used: `debug.stale` (and ended) if the image changed
    /// since it started, `debug.ended` if it ended, `debug.no_session` if it never existed.
    fn get(&mut self, id: u64, generation: u64) -> Result<&mut Open, Vec<Diagnostic>> {
        match self.open.get(&id) {
            Some(o) if o.generation != generation => {
                self.retire(id, STALE);
                Err(diag(
                    "debug.stale",
                    format!("the codebase changed since debug session {id} started; it has ended"),
                    "start a new session with `debug_start`",
                ))
            }
            Some(o) if o.used.elapsed() >= IDLE => {
                // Its thread has ended on its own.
                self.retire(id, IDLE_END);
                Err(ended(id, IDLE_END))
            }
            Some(_) => {
                self.tick += 1;
                let tick = self.tick;
                let o = self.open.get_mut(&id).expect("just found");
                o.tick = tick;
                o.used = Instant::now();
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

    /// After a call on session `id`: forgets it if its program has ended (its thread is gone),
    /// and turns a session error into diagnostics (A17).
    fn settle<T>(&mut self, id: u64, r: Result<T, DebugError>) -> Result<T, Vec<Diagnostic>> {
        let gone = self.open.get(&id).is_none_or(|o| o.session.is_ended());
        self.tidy(id);
        r.map_err(|e| match e {
            DebugError::Ended => ended(id, if gone { FINISHED } else { FINAL }),
            DebugError::BadFrame(m) => {
                diag("mcp.bad_params", m, "`debug_frames` lists the frames")
            }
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
        })
    }

    /// Forgets session `id` if its program has ended (its thread is gone).
    fn tidy(&mut self, id: u64) {
        if self.open.get(&id).is_some_and(|o| o.session.is_ended()) {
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
    st.debug.make_room();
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
        tick: 0,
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
    let r = st.debug.settle(p.session, r)?;
    Ok(report_json(r, done))
}

pub fn set_break(st: &mut State, p: DebugBreakParams) -> Reply {
    let o = st.debug.get(p.session, st.generation)?;
    let cx = st.cb.eval_context().map_err(one)?;
    let Some(member) = cx.resolver().term(&p.name) else {
        // The store's own not-found error, with its suggestions; or a name that is not a
        // definition's.
        return Err(match st.cb.view(&p.name) {
            Err(d) => one(d),
            Ok(_) => diag(
                "store.not_found",
                format!("`{}` is not a definition's current name", p.name),
                "breakpoints take a definition's current full name, as `view` shows it",
            ),
        });
    };
    let enable = p.enable.unwrap_or(true);
    let r = o.session.set_break(member, enable);
    let reachable = st.debug.settle(p.session, r)?;
    Ok(json!({ "name": p.name, "enabled": enable, "reachable": reachable }))
}

pub fn frames(st: &mut State, p: DebugSessionParams) -> Reply {
    let o = st.debug.get(p.session, st.generation)?;
    let r = o.session.frames();
    Ok(frames_json(&st.debug.settle(p.session, r)?))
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
    let o = debug.get(p.session, *generation)?;
    let r = (|| {
        let site = o.session.frame_site(p.task, p.frame)?;
        let at = match (site.member, &o.entry) {
            (Some((h, i)), _) => ProbeAt::Member(h, i),
            (None, Some((src, def))) => ProbeAt::Entry(src, def),
            (None, None) => {
                return Err(DebugError::BadFrame(format!(
                    "frame {} is the check harness, which has no source; evaluate in a frame of \
                     the property or what it calls",
                    p.frame
                )));
            }
        };
        let cx = cb
            .eval_context()
            .map_err(|d| DebugError::Diagnostics(one(d)))?;
        let probe = cb
            .debug_probe(&cx, at, site.node, &p.expr)
            .map_err(DebugError::Diagnostics)?;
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
        )
        .map_err(DebugError::Diagnostics)?;
        let value = o.session.eval(site, ext, probe.scope)?;
        Ok(json!({
            "value": value,
            "type": probe.type_text,
            "effects": probe.effects.names(),
        }))
    })();
    debug.settle(p.session, r)
}

/// Ends the session. A session the codebase changed under ends here too, without an error.
pub fn end(st: &mut State, p: DebugSessionParams) -> Reply {
    if st.debug.open.contains_key(&p.session) {
        st.debug.retire(p.session, ENDED);
    } else {
        st.debug.get(p.session, st.generation)?;
    }
    Ok(json!({ "ended": true }))
}
