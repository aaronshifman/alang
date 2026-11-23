#![allow(clippy::result_large_err)]

use alang_interp::*;
use alang_store::Codebase;

fn cb(defs: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(defs).unwrap_or_else(|d| panic!("{d:#?}"));
    c
}

fn run(c: &Codebase, e: &str) -> Result<String, Vec<alang_syntax::Diagnostic>> {
    eval(
        c,
        e,
        &Config {
            check_leaks: true,
            ..Config::default()
        },
    )
    .map(|r| match r.outcome {
        EvalOutcome::Value(v) => v,
        o => panic!("{o:?}"),
    })
}

const POWER: &str = "(def power (fn (n x) (if (<= n 0) (quote 1) (quote (* (splice x) (splice (power (- n 1) x)))))))\n\
                     (def cube : (-> Int Int) (splice (quote (fn (y) (splice (power 3 (quote y)))))))";

#[test]
fn splices_expand_on_use() {
    let c = cb(POWER);
    assert_eq!(run(&c, "(cube 3)").unwrap(), "27");
    assert_eq!(run(&c, "(+ (cube 2) (cube 1))").unwrap(), "9");
    let c =
        cb("(def two (quote (+ 1 1)))\n(def four (splice (quote (+ (splice two) (splice two)))))");
    assert_eq!(run(&c, "four").unwrap(), "4");
}

#[test]
fn recursive_generated_code_refers_to_itself() {
    let c = cb(
        "(def count : (-> Int Int) (splice (quote (fn (n) (if (<= n 0) 0 (+ 1 (count (- n 1))))))))",
    );
    assert_eq!(run(&c, "(count 5)").unwrap(), "5");
}

#[test]
fn splice_errors() {
    // The generated `x = (+ 1 x)` is a CAF that refers to itself, exactly as if written by hand.
    let c = cb("(def x : Int (splice (quote (+ 1 x))))");
    assert_eq!(run(&c, "x").unwrap_err()[0].code, "eval.cyclic_init");
    // Running w's splice expression (stage 0) needs w's own expansion.
    let c = cb("(def s : (Code Int) (quote 1))\n(def w : Int (splice (let ((u w)) s)))");
    assert_eq!(run(&c, "w").unwrap_err()[0].code, "eval.splice_cycle");
    // A fault while running a splice is blamed on the spliced definition.
    let c = cb("(def boom : Int (splice (panic \"no\")))");
    let d = &run(&c, "boom").unwrap_err()[0];
    assert_eq!(
        (d.code.as_str(), d.path.as_deref()),
        ("eval.panic", Some("boom"))
    );
}
