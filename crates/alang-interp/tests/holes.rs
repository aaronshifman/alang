//! Typed holes at run time (TH1): reaching one faults `eval.hole` at its path, and
//! `catch-fault` can't hide it.
#![allow(clippy::result_large_err)]

use alang_interp::*;
use alang_store::Codebase;
use alang_syntax::Diagnostic;

fn fresh() -> Codebase {
    Codebase::open_in_memory().unwrap()
}

/// The shown value, or the first diagnostic.
fn run(cb: &Codebase, expr: &str) -> Result<String, Diagnostic> {
    match eval(cb, expr, &Config::default()) {
        Ok(e) => Ok(match e.outcome {
            EvalOutcome::Value(v) => v,
            EvalOutcome::Exited(n) => format!("exit {n}"),
        }),
        Err(mut ds) => Err(ds.remove(0)),
    }
}

#[test]
fn reaching_a_hole_faults_with_its_name_and_path() {
    let mut cb = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) (+ x ?acc)))")
        .unwrap();
    let err = run(&cb, "(f 1)").unwrap_err();
    assert_eq!(err.code, "eval.hole");
    assert!(err.message.contains("?acc"), "{}", err.message);
    assert_eq!(err.path.as_deref(), Some("f/body/fn-body/arg[1]"));
}

#[test]
fn an_anonymous_hole_is_named_by_number() {
    let mut cb = fresh();
    cb.define("(def f (fn (x) (if x 1 ?)))").unwrap();
    assert_eq!(run(&cb, "(f true)").unwrap(), "1");
    let err = run(&cb, "(f false)").unwrap_err();
    assert_eq!(err.code, "eval.hole");
    assert!(err.message.contains("?1"), "{}", err.message);
    assert_eq!(err.path.as_deref(), Some("f/body/fn-body/else"));
}

#[test]
fn a_hole_in_an_eval_expression_faults_too() {
    let cb = fresh();
    let err = run(&cb, "(+ 1 ?)").unwrap_err();
    assert_eq!(err.code, "eval.hole");
    assert!(err.message.contains("?1"), "{}", err.message);
    assert_eq!(err.path.as_deref(), Some("expr/arg[1]"));
}

#[test]
fn catch_fault_does_not_catch_a_hole() {
    let mut cb = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?))").unwrap();
    let err = run(&cb, "(catch-fault (fn () (f 1)))").unwrap_err();
    assert_eq!(err.code, "eval.hole");
    // A panic in the same place is caught, so it is the hole that gets through.
    cb.define("(def g : (-> Int Int) (fn (x) (panic \"no\")))")
        .unwrap();
    assert!(
        run(&cb, "(catch-fault (fn () (g 1)))")
            .unwrap()
            .starts_with("(Err"),
    );
}

#[test]
fn a_hole_in_a_spawned_task_is_not_caught_either() {
    let mut cb = fresh();
    cb.define("(def f : (-> Int Int) (fn (x) ?))").unwrap();
    let err = run(
        &cb,
        "(catch-fault (fn () (scope (fn (s) (await (spawn (fn () (f 1)) s))))))",
    )
    .unwrap_err();
    assert_eq!(err.code, "eval.hole");
}
