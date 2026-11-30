//! `catch-fault` and `within` (N7a): same-task catch points for faults and deadlines.
#![allow(clippy::result_large_err)]

use std::time::Duration;

use alang_interp::*;
use alang_store::Codebase;
use alang_syntax::Diagnostic;

fn cfg(seed: u64) -> Config {
    Config {
        seed,
        max_steps: 50_000_000,
        timeout: Duration::from_secs(60),
        check_leaks: true,
        no_reuse: true,
        ..Config::default()
    }
}

fn run_with(defs: &str, expr: &str, cfg: &Config) -> Result<String, Diagnostic> {
    let mut cb = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        cb.define(defs).unwrap_or_else(|d| panic!("{d:#?}"));
    }
    match eval(&cb, expr, cfg) {
        Ok(e) => Ok(match e.outcome {
            EvalOutcome::Value(v) => v,
            EvalOutcome::Exited(n) => format!("exit {n}"),
        }),
        Err(mut ds) => Err(ds.remove(0)),
    }
}

fn value_in(defs: &str, expr: &str) -> String {
    run_with(defs, expr, &cfg(0)).unwrap_or_else(|d| panic!("{expr}: {d:#?}"))
}

fn value(expr: &str) -> String {
    value_in("", expr)
}

fn fault_in(defs: &str, expr: &str, cfg: &Config) -> Diagnostic {
    match run_with(defs, expr, cfg) {
        Ok(v) => panic!("{expr}: expected a fault, got {v}"),
        Err(d) => d,
    }
}

#[test]
fn catch_fault_returns_ok_for_a_value() {
    assert_eq!(value("(catch-fault (fn () 41))"), "(Ok 41)");
}

#[test]
fn catch_fault_catches_panic() {
    assert_eq!(
        value("(catch-fault (fn () (panic \"boom\")))"),
        "(Err (Pair \"eval.panic\" \"boom\"))"
    );
}

#[test]
fn catch_fault_catches_a_runtime_fault() {
    assert_eq!(
        value("(catch-fault (fn () (/ 1 0)))"),
        "(Err (Pair \"eval.div_by_zero\" \"division by zero\"))"
    );
}

#[test]
fn catch_fault_releases_frames() {
    // The Ref and the frames holding it are released on the way to the catch point; the leak
    // check (an empty heap but for the result) holds.
    assert_eq!(
        value(
            "(catch-fault (fn () (let ((r (ref 1)) (u (ref-set! 2 r)) (n (ref-get r))) \
             (if (eq n 2) (panic \"held\") n))))"
        ),
        "(Err (Pair \"eval.panic\" \"held\"))"
    );
}

#[test]
fn catch_fault_catches_a_fault_in_a_child_scope() {
    assert_eq!(
        value(
            "(catch-fault (fn () (scope (fn (s) (let ((a (spawn (fn () (sleep 1000)) s))) \
             (await (spawn (fn () (panic \"c\")) s)))))))"
        ),
        "(Err (Pair \"eval.panic\" \"c\"))"
    );
}

#[test]
fn catch_fault_leaves_the_task_running_after_a_child_fault() {
    // The scope owner was told to unwind because its child faulted; once caught, it is not
    // cancelled: it reaches more yield points and returns.
    assert_eq!(
        value(
            "(let ((r (catch-fault (fn () (scope (fn (s) (await (spawn (fn () (panic \"c\")) s))))))) \
             (u (sleep 5)) (v (yield unit))) r)"
        ),
        "(Err (Pair \"eval.panic\" \"c\"))"
    );
}

#[test]
fn catch_fault_does_not_catch_cancellation() {
    assert_eq!(
        value("(timeout 10 (fn () (catch-fault (fn () (sleep 1000)))))"),
        "(None)"
    );
}

#[test]
fn catch_fault_does_not_catch_run_wide_faults() {
    let c = Config {
        max_steps: 10_000,
        ..cfg(0)
    };
    let d = fault_in(
        "(def spin (fn (n) (spin (+ n 1))))",
        "(catch-fault (fn () (spin 0)))",
        &c,
    );
    assert_eq!(d.code, "eval.budget_exceeded");
}

#[test]
fn catch_fault_does_not_catch_deadlock() {
    let d = fault_in("", "(catch-fault (fn () (recv (chan 1))))", &cfg(0));
    assert_eq!(d.code, "deadlock");
}

#[test]
fn catch_fault_does_not_catch_exit() {
    assert_eq!(value("(catch-fault (fn () (exit 3)))"), "exit 3");
}

#[test]
fn catch_fault_catches_a_stack_overflow() {
    let c = Config {
        max_depth: 1000,
        ..cfg(0)
    };
    let r = run_with(
        "(def deep (fn (n) (+ 1 (deep n))))",
        "(match (catch-fault (fn () (deep 0))) ((Ok n) \"ok\") ((Err (Pair c m)) c))",
        &c,
    )
    .unwrap();
    assert_eq!(r, "\"eval.stack_overflow\"");
}

fn type_of_f(src: &str) -> String {
    let prog = alang_syntax::parse_program(src).unwrap();
    let checked = alang_types::check_program(&alang_types::Env::new(), &prog)
        .unwrap_or_else(|ds| panic!("{src}: {ds:#?}"));
    let d = checked.defs.iter().find(|d| d.name == "f").unwrap();
    alang_types::type_text(&d.scheme.to_surface())
}

#[test]
fn catch_fault_removes_exn() {
    let t = type_of_f("(def f (fn () (catch-fault (fn () (panic \"x\")))))");
    assert!(!t.contains("exn"), "{t}");
    let t = type_of_f("(def f (fn () (catch-fault (fn () (println \"x\")))))");
    assert!(!t.contains("exn"), "{t}");
    assert!(t.contains("io"), "{t}");
}

const STATE: &str = "(effect Ask (ask : (-> Int)))\n";

#[test]
fn catch_fault_keeps_user_effects() {
    assert_eq!(
        value_in(
            STATE,
            "(handle (catch-fault (fn () (+ (ask) 1))) (ask (k) (k 41)))"
        ),
        "(Ok 42)"
    );
    assert_eq!(
        value_in(
            STATE,
            "(handle (catch-fault (fn () (if (eq (ask) 0) (panic \"zero\") 1))) (ask (k) (k 0)))"
        ),
        "(Err (Pair \"eval.panic\" \"zero\"))"
    );
}

#[test]
fn within_returns_some_in_time() {
    assert_eq!(
        value("(within 100 (fn () (let ((u (sleep 10))) 7)))"),
        "(Some 7)"
    );
}

#[test]
fn within_unwinds_at_the_deadline() {
    assert_eq!(
        value(
            "(let ((t0 (now-ms)) (r (within 50 (fn () (sleep 1000)))) (t1 (now-ms))) \
             (Pair r (- t1 t0)))"
        ),
        "(Pair (None) 50)"
    );
}

#[test]
fn within_zero_completes_without_yield() {
    assert_eq!(value("(within 0 (fn () 3))"), "(Some 3)");
    // It unwinds at the first yield point.
    assert_eq!(
        value("(within 0 (fn () (let ((u (yield unit))) 3)))"),
        "(None)"
    );
    assert_eq!(
        value("(within -5 (fn () (let ((u (yield unit))) 3)))"),
        "(None)"
    );
}

#[test]
fn within_needs_no_sendable_result() {
    assert_eq!(
        value("(match (within 100 (fn () (ref 1))) ((Some r) (ref-get r)) ((None) 0))"),
        "1"
    );
}

#[test]
fn within_unwinds_a_scope_inside() {
    assert_eq!(
        value("(within 50 (fn () (scope (fn (s) (await (spawn (fn () (sleep 1000)) s))))))"),
        "(None)"
    );
}

#[test]
fn outer_within_passes_inner_catch() {
    assert_eq!(
        value("(within 50 (fn () (catch-fault (fn () (sleep 1000)))))"),
        "(None)"
    );
    assert_eq!(
        value("(within 50 (fn () (within 500 (fn () (sleep 1000)))))"),
        "(None)"
    );
    // The inner one expires first: the outer one gets its None.
    assert_eq!(
        value("(within 500 (fn () (within 50 (fn () (sleep 1000)))))"),
        "(Some (None))"
    );
}

#[test]
fn inner_within_fault_reaches_catch() {
    assert_eq!(
        value("(catch-fault (fn () (within 50 (fn () (panic \"p\")))))"),
        "(Err (Pair \"eval.panic\" \"p\"))"
    );
}

/// Proto b3's emit handler: each `emit` gives a `Piece` holding the rest of the body.
const OUT: &str = "(effect Out (emit : (-> Int Unit)))\n\
    (data (Step e) (Piece Int (-> Unit (! e (Step e)))) (End))\n\
    (def run-out (fn (body) (handle (let ((u (body unit))) (End)) \
      (emit (b k) (Piece b (fn (u) (k unit)))))))\n";

#[test]
fn a_continuation_resumes_under_catch_fault() {
    assert_eq!(
        value_in(
            OUT,
            "(match (catch-fault (fn () (run-out (fn (u) (let ((a (emit 1))) (panic \"late\")))))) \
             ((Err p) (Err p)) \
             ((Ok (End)) (Ok 0)) \
             ((Ok (Piece b next)) (match (catch-fault (fn () (next unit))) \
               ((Ok s) (Ok b)) ((Err p) (Err p)))))"
        ),
        "(Err (Pair \"eval.panic\" \"late\"))"
    );
}

#[test]
fn catch_and_within_are_deterministic_across_seeds() {
    let rows = [
        ("", "(catch-fault (fn () 41))"),
        ("", "(catch-fault (fn () (panic \"boom\")))"),
        (
            "",
            "(catch-fault (fn () (scope (fn (s) (let ((a (spawn (fn () (sleep 1000)) s))) \
             (await (spawn (fn () (panic \"c\")) s)))))))",
        ),
        (
            "",
            "(timeout 10 (fn () (catch-fault (fn () (sleep 1000)))))",
        ),
        ("", "(within 100 (fn () (let ((u (sleep 10))) 7)))"),
        ("", "(within 50 (fn () (sleep 1000)))"),
        ("", "(within 50 (fn () (catch-fault (fn () (sleep 1000)))))"),
        (
            "",
            "(catch-fault (fn () (within 50 (fn () (panic \"p\")))))",
        ),
        (
            OUT,
            "(match (run-out (fn (u) (let ((a (emit 1))) (panic \"late\")))) \
             ((End) (Ok 0)) \
             ((Piece b next) (match (catch-fault (fn () (next unit))) \
               ((Ok s) (Ok b)) ((Err p) (Err p)))))",
        ),
    ];
    for (defs, expr) in rows {
        let first = run_with(defs, expr, &cfg(0)).map_err(|d| d.code);
        for seed in 1..5 {
            assert_eq!(
                run_with(defs, expr, &cfg(seed)).map_err(|d| d.code),
                first,
                "seed {seed}: {expr}"
            );
        }
    }
}
