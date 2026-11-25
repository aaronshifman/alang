//! Helpers shared by the debug session tests.
#![allow(dead_code)]

use std::sync::Arc;
use std::time::Duration;

use alang_interp::debug::*;
use alang_interp::*;
use alang_store::{Codebase, HDef};

/// The evaluated expression a session runs: its source and HIR.
pub type Entry = (String, HDef);

/// A session over `expr` in a codebase with `defs`.
pub fn session(defs: &str, expr: &str) -> (Session, Report) {
    session_with(defs, expr, long(), IDLE)
}

/// `session` with its own run limits and idle timeout.
pub fn session_with(defs: &str, expr: &str, config: Config, idle: Duration) -> (Session, Report) {
    let (_, s, r, _) = session_in(codebase(defs), expr, config, idle);
    (s, r)
}

/// `session`, also returning the codebase.
pub fn session_cb(defs: &str, expr: &str) -> (Codebase, Session, Report, Entry) {
    session_in(codebase(defs), expr, long(), IDLE)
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
pub fn session_in(
    cb: Codebase,
    expr: &str,
    config: Config,
    idle: Duration,
) -> (Codebase, Session, Report, Entry) {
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
        args: None,
        hold: false,
        idle,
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
    }
}

pub fn steps(s: &mut Session, modes: &[Mode]) -> Vec<String> {
    modes.iter().map(|m| at(&s.step(*m).unwrap())).collect()
}

pub fn member(cb: &Codebase, name: &str) -> (alang_store::Hash, u32) {
    cb.eval_context().unwrap().resolver().term(name).unwrap()
}
