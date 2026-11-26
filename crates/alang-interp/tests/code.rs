#![allow(clippy::result_large_err)]

use alang_interp::*;
use alang_store::Codebase;

fn cb(defs: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap();
    }
    c
}

fn val(c: &Codebase, e: &str) -> String {
    match eval(
        c,
        e,
        &Config {
            check_leaks: true,
            ..Config::default()
        },
    )
    .unwrap_or_else(|d| panic!("{e}: {d:?}"))
    .outcome
    {
        EvalOutcome::Value(v) => v,
        o => panic!("{o:?}"),
    }
}

#[test]
fn quotes_print_as_source() {
    let c = cb("(def two (quote (+ 1 1)))\n(def inc (fn (x) (+ x 1)))");
    assert_eq!(val(&c, "(quote (+ 1 2))"), "(quote (+ 1 2))");
    assert_eq!(
        val(&c, "(quote (+ (splice two) (splice two)))"),
        "(quote (+ (+ 1 1) (+ 1 1)))"
    );
    assert_eq!(
        val(&c, "(quote (fn (y) (inc y)))"),
        "(quote (fn (v%1) (inc v%1)))"
    );
    assert_eq!(val(&c, "(quote \"a\\nb\")"), "(quote \"a\\nb\")");
}

#[test]
fn spliced_binders_are_hygienic() {
    // Both lambdas bind `x` in the source; the printed code keeps them apart.
    let c = cb("(def k (quote (fn (x) x)))");
    assert_eq!(
        val(&c, "(quote (fn (x) ((splice k) x)))"),
        "(quote (fn (v%1) ((fn (v%2) v%2) v%1)))"
    );
}

#[test]
fn open_code_through_functions() {
    let c = cb(
        "(def power (fn (n x) (if (<= n 0) (quote 1) (quote (* (splice x) (splice (power (- n 1) x)))))))",
    );
    assert_eq!(
        val(&c, "(quote (fn (y) (splice (power 2 (quote y)))))"),
        "(quote (fn (v%1) (* v%1 (* v%1 1))))"
    );
}

#[test]
fn code_values_compare_by_their_source() {
    let c = cb("");
    // Alpha-equivalent code is equal. (Code of a function type is not first-order to the
    // checker, so the binders here are `let`s.)
    assert_eq!(
        val(&c, "(eq (quote (let ((a 1)) a)) (quote (let ((b 1)) b)))"),
        "true"
    );
    assert_eq!(val(&c, "(eq (quote 1) (quote 2))"), "false");
    assert_eq!(val(&c, "(show (quote (+ 1 2)))"), "\"(quote (+ 1 2))\"");
}

#[test]
fn constructors_patterns_and_lets() {
    let c = cb("(data L (N) (C Int L))\n(def v%1 7)");
    assert_eq!(
        val(
            &c,
            "(quote (match (C 1 (N)) ((C h _) (let ((a h) (b 2)) (+ a b))) ((N) v%1)))"
        ),
        "(quote (match (C 1 (N)) ((C v%%1 _) (let ((v%%2 v%%1) (v%%3 2)) (+ v%%2 v%%3))) ((N) v%1)))"
    );
}

fn err(c: &Codebase, e: &str) -> alang_syntax::Diagnostic {
    eval(c, e, &Config::default()).unwrap_err().remove(0)
}

#[test]
fn deep_code_is_refused_not_a_crash() {
    // Runs on the normal test thread: every recursive consumer of code is bounded by its depth.
    let c = cb("(def gen (fn (n) (if (eq n 0) (quote 0) (quote (+ 1 (splice (gen (- n 1))))))))");
    assert_eq!(err(&c, "(show (gen 5000))").code, "eval.code_too_deep");
    assert!(val(&c, "(gen 100)").starts_with("(quote (+ 1 (+ 1 "));
}

#[test]
fn printing_shared_code_is_charged_to_the_budget() {
    // Each level shares its subterm twice, so the printed code doubles in size per level: 2^24
    // nodes, past the step budget, while building it takes a few hundred steps. Whether the walk
    // is charged is a matter of steps, not time: the timeout is set far out so that a walk that
    // is not charged ends in `eval.timeout` (or a value), never in `eval.budget_exceeded`, and a
    // loaded machine cannot fail the test (a 3 s wall-clock bound here used to).
    let c =
        cb("(def dbl (fn (n c) (if (eq n 0) c (dbl (- n 1) (quote (+ (splice c) (splice c)))))))");
    let config = Config {
        timeout: std::time::Duration::from_secs(600),
        ..Config::default()
    };
    let d = eval(&c, "(eq (dbl 24 (quote 1)) (dbl 24 (quote 1)))", &config)
        .unwrap_err()
        .remove(0);
    assert_eq!(d.code, "eval.budget_exceeded", "{d:?}");
}

#[test]
fn extruded_variables_print_as_free() {
    // `x` escapes its binder through a Ref; next to a copy of that binder it is still free.
    let c = cb("");
    let v = val(
        &c,
        "(let ((r (ref (quote 0)))
               (k (quote (fn (x) (splice (let ((u (ref-set! r (quote x)))) (quote x)))))))
           (quote ((splice k) (splice (ref-get r)))))",
    );
    assert!(v.starts_with("(quote ((fn (v%1) v%1) v%free"), "{v}");
}
