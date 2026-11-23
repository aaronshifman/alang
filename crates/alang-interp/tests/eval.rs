#![allow(clippy::result_large_err)]

use std::time::Duration;

use alang_interp::*;
use alang_store::Codebase;

fn cb(defs: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap();
    }
    c
}

#[test]
fn values_types_and_output() {
    let c = cb("(def inc (fn (x) (+ x 1)))");
    let e = eval(&c, "(inc 41)", &Config::default()).unwrap();
    assert_eq!(
        (e.outcome, e.type_text.as_str(), e.stdout.as_str()),
        (EvalOutcome::Value("42".into()), "Int", "")
    );
    let e = eval(&c, "(let ((u (println \"hi\"))) inc)", &Config::default()).unwrap();
    assert_eq!(
        (e.outcome, e.type_text.as_str(), e.stdout.as_str()),
        (
            EvalOutcome::Value("<function>".into()),
            "(-> Int Int)",
            "hi\n"
        )
    );
    let e = eval(&c, "(exit 3)", &Config::default()).unwrap();
    assert_eq!(e.outcome, EvalOutcome::Exited(3));
}

#[test]
fn errors_are_diagnostics() {
    let c = cb("(def boom (fn (x) (let ((u (println \"before\"))) (/ x 0))))");
    let d = &eval(&c, "(boom 1)", &Config::default()).unwrap_err()[0];
    assert_eq!(
        (d.code.as_str(), d.path.as_deref()),
        ("eval.div_by_zero", Some("boom"))
    );
    assert!(d.message.contains("`boom`"), "{}", d.message);
    assert!(d.hint.as_deref().unwrap_or("").contains("before"), "{d:?}");
    assert_eq!(
        eval(&c, "(quote 1)", &Config::default()).unwrap_err()[0].code,
        "eval.unsupported"
    );
    assert_eq!(
        eval(&c, "(boom", &Config::default()).unwrap_err()[0].code,
        "parse.unexpected_eof"
    );
    assert_eq!(
        eval(&c, "(boom \"x\")", &Config::default()).unwrap_err()[0].code,
        "type.mismatch"
    );
    let tiny = Config {
        max_steps: 100,
        timeout: Duration::from_secs(5),
        ..Config::default()
    };
    let spin = cb("(def spin (fn (n) (spin n)))");
    assert_eq!(
        eval(&spin, "(spin 0)", &tiny).unwrap_err()[0].code,
        "eval.budget_exceeded"
    );
}

#[test]
fn faults_blame_the_exact_definition() {
    let c = cb("(def a/b (fn (x) (/ x 0)))");
    let d = &eval(&c, "(a/b 1)", &Config::default()).unwrap_err()[0];
    assert_eq!(d.path.as_deref(), Some("a/b"));
    assert!(d.message.contains("`a/b`"), "{}", d.message);
    let d = &eval(&cb(""), "((fn (g) (g 1 0)) %)", &Config::default()).unwrap_err()[0];
    assert_eq!(
        (d.code.as_str(), d.path.as_deref()),
        ("eval.div_by_zero", Some("expr"))
    );
}

#[test]
fn the_output_hint_keeps_the_tail() {
    let long = format!("{}é{}END", "a".repeat(3000), "b".repeat(1996));
    let src = format!("(let ((u (print \"{long}\"))) (/ 1 0))");
    let d = &eval(&cb(""), &src, &Config::default()).unwrap_err()[0];
    let hint = d.hint.as_deref().unwrap();
    assert!(hint.ends_with("END"), "{hint}");
    assert!(hint.contains('…'), "{hint}");
    assert!(!hint.contains("aa"), "{hint}");
    assert!(hint.len() < 2100, "{}", hint.len());
}
