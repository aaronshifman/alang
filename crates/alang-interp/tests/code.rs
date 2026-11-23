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
