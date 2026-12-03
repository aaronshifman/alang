#![allow(clippy::result_large_err)]
//! LR1: `letrec` groups run in the interpreter, free everything they make (the leak check), and
//! recurse in their tail in constant stack.

use alang_interp::*;
use alang_store::Codebase;

fn cb(defs: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap_or_else(|ds| panic!("{ds:#?}"));
    }
    c
}

/// The leak check, with room for the deep recursions on a loaded machine.
fn leak_checked() -> Config {
    Config {
        check_leaks: true,
        max_steps: 100_000_000,
        timeout: std::time::Duration::from_secs(120),
        ..Config::default()
    }
}

fn value(c: &Codebase, src: &str) -> String {
    match eval(c, src, &leak_checked())
        .unwrap_or_else(|d| panic!("{d:#?}"))
        .outcome
    {
        EvalOutcome::Value(v) => v,
        o => panic!("{o:?}"),
    }
}

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n";

#[test]
fn mutual_recursion_runs() {
    let c = cb(
        "(def ev? (fn (n) (letrec ((ev (fn (k) (if (eq k 0) true (od (- k 1))))) \
                                   (od (fn (k) (if (eq k 0) false (ev (- k 1)))))) (ev n))))",
    );
    assert_eq!(value(&c, "(ev? 10)"), "true");
    assert_eq!(value(&c, "(ev? 7)"), "false");
}

#[test]
fn members_capture_outer_locals() {
    let c = cb(&format!(
        "{LIST}(def add-all (fn (k xs) (letrec ((go (fn (ys) (match ys ((Nil) (Nil)) ((Cons y r) (Cons (+ y k) (go r))))))) (go xs))))"
    ));
    assert_eq!(
        value(&c, "(add-all 10 (Cons 1 (Cons 2 (Nil))))"),
        "(Cons 11 (Cons 12 (Nil)))"
    );
}

#[test]
fn deep_tail_recursion_runs_in_constant_stack() {
    let c = cb("(def count (fn (n) (letrec ((go (fn (k) (if (eq k 0) 0 (go (- k 1)))))) (go n))))");
    // Past max_depth (1e6 frames): only a real tail call gets there.
    assert_eq!(value(&c, "(count 3000000)"), "0");
}

#[test]
fn mutual_tail_recursion_runs_in_constant_stack() {
    let c = cb(
        "(def ev? (fn (n) (letrec ((ev (fn (k) (if (eq k 0) true (od (- k 1))))) \
                                   (od (fn (k) (if (eq k 0) false (ev (- k 1)))))) (ev n))))",
    );
    assert_eq!(value(&c, "(ev? 2000001)"), "false");
}

#[test]
fn escaping_members_work_and_free_everything() {
    let c = cb(&format!(
        "{LIST}(def mk (fn (k) (letrec ((f (fn (n) (if (eq n 0) k (g (- n 1))))) \
                                         (g (fn (n) (f n)))) g)))\n\
         (def store (fn (k) (Cons (mk k) (Cons (mk (+ k 1)) (Nil)))))\n\
         (def first (fn (xs) (match xs ((Cons h _) h) ((Nil) (fn (n) 0)))))"
    ));
    assert_eq!(value(&c, "((mk 7) 5)"), "7");
    assert_eq!(value(&c, "((first (store 3)) 4)"), "3");
    assert_eq!(value(&c, "(let ((r (ref (mk 1)))) ((ref-get r) 2))"), "1");
}

#[test]
fn a_lambda_inside_a_member_captures_a_sibling() {
    let c = cb(&format!(
        "{LIST}(def map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons (f x) (map f r))))))\n\
         (def depths (fn (k xs) (letrec ((d (fn (n) (if (eq n 0) k (+ 1 (d (- n 1)))))) \
                                         (all (fn (ys) (map (fn (y) (d y)) ys)))) (all xs))))"
    ));
    assert_eq!(
        value(&c, "(depths 100 (Cons 0 (Cons 3 (Nil))))"),
        "(Cons 100 (Cons 103 (Nil)))"
    );
}

#[test]
fn nested_groups_capture_an_outer_member() {
    let c = cb(
        "(def f (fn (k) (letrec ((outer (fn (n) (if (eq n 0) k (outer (- n 1)))))) \
                          (letrec ((inner (fn (m) (if (eq m 0) (outer 3) (inner (- m 1)))))) \
                            (inner 4)))))",
    );
    assert_eq!(value(&c, "(f 9)"), "9");
}

#[test]
fn a_two_argument_member_and_partial_application() {
    let c = cb(
        "(def sum-to (fn (n) (letrec ((go (fn (k acc) (if (eq k 0) acc (go (- k 1) (+ acc k)))))) \
                                (let ((start (go n))) (start 0)))))",
    );
    assert_eq!(value(&c, "(sum-to 100)"), "5050");
    assert_eq!(value(&c, "(sum-to 1000000)"), "500000500000");
}

#[test]
fn letrec_in_quote_is_refused() {
    let c = cb("");
    let r = eval(
        &c,
        "(quote (letrec ((f (fn (x) x))) f))",
        &Config::default(),
    );
    let ds = r.expect_err("a letrec inside a quote lowers");
    assert_eq!(ds[0].code, "eval.unsupported", "{ds:#?}");
    assert!(ds[0].message.contains("`letrec` inside `quote`"), "{ds:#?}");
}
