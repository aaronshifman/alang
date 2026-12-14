//! Faults report their source location and a short backtrace (debugger spec §2).

use std::time::Duration;

use alang_interp::*;
use alang_store::Codebase;

fn fault(defs: &str, expr: &str) -> alang_syntax::Diagnostic {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(defs).unwrap();
    let cfg = Config {
        timeout: Duration::from_secs(300),
        ..Config::default()
    };
    eval(&cb, expr, &cfg).unwrap_err().remove(0)
}

#[test]
fn a_panic_points_at_its_call() {
    // `(+ 0 …)` keeps the entry frame: a call in tail position replaces its caller's frame,
    // so it would not appear in the backtrace.
    let d = fault(
        "(def f (fn (x) (if (< x 0) (panic \"neg\") x)))\n(def g (fn (y) (+ 1 (f y))))",
        "(+ 0 (g -1))",
    );
    assert_eq!(d.code, "eval.panic");
    // The message is unchanged: `neg (in `f`, #HASH)`.
    assert!(
        d.message.starts_with("neg (in `f`, #") && d.message.ends_with(')'),
        "{}",
        d.message
    );
    assert_eq!(d.path.as_deref(), Some("f/body/fn-body/then"));
    let hint = d.hint.unwrap();
    assert!(
        hint.starts_with("backtrace:\n  in f: (panic \"neg\")\n  in g: (f y)\n  in expr: (g -1)"),
        "{hint}"
    );
}

#[test]
fn division_by_zero_and_out_of_bounds_are_located() {
    let d = fault("(def d (fn (x) (/ x 0)))", "(d 3)");
    assert_eq!(
        (d.code.as_str(), d.path.as_deref()),
        ("eval.div_by_zero", Some("d/body/fn-body"))
    );
    let d = fault("(def a (fn (i) (array-get i (array-new 1 0))))", "(a 5)");
    assert_eq!(d.code, "eval.index_out_of_bounds");
    let hint = d.hint.unwrap();
    assert!(
        hint.starts_with("backtrace:\n  in a: (array-get i (array-new 1 0))"),
        "{hint}"
    );
}

#[test]
fn a_stack_overflow_backtrace_is_short() {
    let d = fault("(def f (fn (n) (+ 1 (f n))))", "(+ 0 (f 0))");
    assert_eq!(d.code, "eval.stack_overflow");
    let hint = d.hint.unwrap();
    let lines: Vec<&str> = hint.lines().collect();
    assert_eq!(lines[0], "backtrace:");
    assert_eq!(lines.len(), 1 + 6 + 1 + 2, "{hint}");
    assert!(
        lines[7].starts_with("  … ") && lines[7].ends_with(" more frames"),
        "{hint}"
    );
    assert_eq!(lines[9], "  in expr: (f 0)");
}

#[test]
fn output_before_the_fault_still_follows() {
    let d = fault(
        "(def f (fn () (let ((u (println \"hi\"))) (panic \"x\"))))",
        "(f)",
    );
    let hint = d.hint.unwrap();
    assert!(
        hint.contains("backtrace:") && hint.ends_with("output before the fault:\nhi\n"),
        "{hint}"
    );
}

#[test]
fn a_fault_re_raised_by_await_keeps_the_childs_trace() {
    let d = fault(
        "(def boom (fn (x) (+ 1 (/ x 0))))",
        "(scope (fn (s) (let ((t (spawn (fn () (boom 3)) s))) (await t))))",
    );
    assert_eq!(d.code, "eval.div_by_zero");
    assert_eq!(d.path.as_deref(), Some("boom/body/fn-body/arg[1]"));
    let hint = d.hint.unwrap();
    assert!(hint.starts_with("backtrace:\n  in boom: (/ x 0)"), "{hint}");
}

/// A Cell whose Ref holds the Cell: `(cyc)` returns that Ref.
const CELL: &str = "(data Cell (Cell (Ref (Option Cell))))\n\
    (def cyc (fn () (let ((r (ref (None)))) (do (ref-set! (Some (Cell r)) r) r))))";

#[test]
fn cyclic_values_show_and_fault() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(CELL).unwrap();
    let cfg = Config {
        timeout: Duration::from_secs(300),
        ..Config::default()
    };
    let v = eval(&cb, "(show (cyc))", &cfg).unwrap();
    assert_eq!(
        v.outcome,
        EvalOutcome::Value("\"(ref (Some (Cell <cycle>)))\"".into())
    );
    for (expr, op) in [
        ("(eq (cyc) (cyc))", "eq"),
        ("(compare (cyc) (cyc))", "compare"),
        ("(hash (cyc))", "hash"),
    ] {
        let d = fault(CELL, expr);
        assert_eq!(d.code, "eval.cyclic_value", "{expr}");
        assert_eq!(
            d.message,
            format!("`{op}` reached a cyclic value: a Ref or Array that contains itself")
        );
    }
    // The same cyclic value is `eq` to itself: the identity shortcut comes first (Q5).
    let v = eval(&cb, "(let ((c (cyc))) (eq c c))", &cfg).unwrap();
    assert_eq!(v.outcome, EvalOutcome::Value("true".into()));
}

#[test]
fn a_cyclic_array_shows_its_cycle() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(data T (Leaf) (Node (Array T)))").unwrap();
    let cfg = Config {
        timeout: Duration::from_secs(300),
        ..Config::default()
    };
    let v = eval(
        &cb,
        "(let ((a (array-new 1 (Leaf)))) (do (array-set! 0 (Node a) a) (show a)))",
        &cfg,
    )
    .unwrap();
    assert_eq!(
        v.outcome,
        EvalOutcome::Value("\"(array (Node <cycle>))\"".into())
    );
}
