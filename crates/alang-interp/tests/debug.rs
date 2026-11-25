//! Paused debug sessions: start, step, next, finish and continue (debugger spec §3).
use std::sync::Arc;
use std::time::Duration;

use alang_interp::debug::*;
use alang_interp::*;
use alang_store::Codebase;

/// A session over `expr` in a codebase with `defs`.
fn session(defs: &str, expr: &str) -> (Session, Report) {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(defs).unwrap();
    let cx = cb.eval_context().unwrap();
    let (d, e) = alang_syntax::parse_eval(expr).unwrap();
    let e = cx.resolve_expr(&d, &e).unwrap();
    let def = cx
        .convert(&alang_types::check_expr(cx.env(), &e).unwrap())
        .unwrap();
    let config = Config {
        timeout: Duration::from_secs(300),
        ..Config::default()
    };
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
    Session::start(Start {
        prog: Arc::new(prog),
        maps: Arc::new(maps),
        config,
        args: None,
        hold: false,
        idle: IDLE,
    })
}

fn at(r: &Report) -> String {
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

fn steps(s: &mut Session, modes: &[Mode]) -> Vec<String> {
    modes.iter().map(|m| at(&s.step(*m).unwrap())).collect()
}

const F: &str = "(def f (fn (x) (if (< x 2) x (+ (f (- x 1)) 1))))";

#[test]
fn start_pauses_at_the_first_node() {
    let (_s, r) = session(F, "(f 2)");
    assert_eq!(at(&r), "in expr: (f 2)");
}

#[test]
fn step_visits_nodes_in_evaluation_order() {
    let (mut s, _) = session(F, "(f 2)");
    use Mode::Step;
    assert_eq!(
        steps(&mut s, &[Step, Step, Step, Step, Step, Step, Step, Step]),
        [
            "in f: (if (< x 2) x (+ (f (- x 1)) 1))", // body mark (also the if)
            "in f: (< x 2)",
            "in f: (+ (f (- x 1)) 1)",
            "in f: (f (- x 1))",
            "in f: (- x 1)",
            "in f: (if (< x 2) x (+ (f (- x 1)) 1))", // the recursive call's body
            "in f: (< x 2)",
            "value 2",
        ]
    );
}

#[test]
fn next_runs_calls_made_by_the_current_node() {
    let (mut s, _) = session(F, "(f 2)");
    use Mode::*;
    assert_eq!(
        steps(&mut s, &[Step, Next, Next, Next, Next, Next]),
        [
            "in f: (if (< x 2) x (+ (f (- x 1)) 1))",
            "in f: (< x 2)",
            "in f: (+ (f (- x 1)) 1)",
            "in f: (f (- x 1))",
            "in f: (- x 1)",
            "value 2", // next over (f 1): its frame is deeper; then the rest of f has no stop
        ]
    );
}

#[test]
fn finish_reports_the_returned_value() {
    let (mut s, first) = session(F, "(+ (f 2) 10)");
    // Both entry applications begin at one pc: the outer first.
    assert_eq!(at(&first), "in expr: (+ (f 2) 10)");
    use Mode::*;
    let r = steps(&mut s, &[Step, Step, Finish]);
    assert_eq!(r[0], "in expr: (f 2)");
    assert_eq!(r[1], "in f: (if (< x 2) x (+ (f (- x 1)) 1))");
    assert_eq!(r[2], "returned 2 in expr: (f 2)");
    assert_eq!(steps(&mut s, &[Continue]), ["value 12"]);
}

#[test]
fn continue_runs_to_the_end_and_the_session_ends() {
    let (mut s, _) = session(F, "(f 3)");
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 3"]);
    assert!(s.is_ended());
    assert_eq!(s.step(Mode::Step).unwrap_err(), DebugError::Ended);
}

#[test]
fn a_fault_pauses_at_the_faulting_node_and_is_final_in_the_entry_task() {
    let (mut s, _) = session("(def d (fn (x) (/ 10 x)))", "(+ 0 (d 0))");
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Fault {
        code,
        location,
        backtrace,
        last,
        ..
    } = &r.stop
    else {
        panic!("{r:?}")
    };
    assert_eq!(code, "eval.div_by_zero");
    assert_eq!(location.as_ref().unwrap().render(), "in d: (/ 10 x)");
    assert_eq!(backtrace, &["in d: (/ 10 x)", "in expr: (d 0)"]);
    assert!(last);
    assert_eq!(s.step(Mode::Step).unwrap_err(), DebugError::Ended);
}

#[test]
fn output_comes_with_the_stop_that_follows_it() {
    let (mut s, _) = session(
        "(def p (fn (x) (let ((u (println \"a\"))) (+ x 1))))",
        "(p 1)",
    );
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(
        (r.stop.clone(), r.stdout.as_str()),
        (Stop::Value("2".into()), "a\n")
    );
}

#[test]
fn an_ended_session_stops_its_thread() {
    let (mut s, _) = session(F, "(f 5)");
    s.end();
    assert!(s.is_ended());
}
