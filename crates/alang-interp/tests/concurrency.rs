#![allow(clippy::result_large_err)]

use std::collections::BTreeSet;
use std::time::Duration;

use alang_interp::*;
use alang_store::Codebase;
use alang_syntax::Diagnostic;

pub const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
    (def spawn-all (fn (s f xs) (match xs ((Nil) (Nil)) ((Cons x t) (Cons (spawn s (fn () (f x))) (spawn-all s f t))))))\n\
    (def await-all (fn (ts) (match ts ((Nil) (Nil)) ((Cons t r) (Cons (await t) (await-all r))))))\n\
    (def spawn-n (fn (s n f) (if (<= n 0) unit (let ((t (spawn s f))) (spawn-n s (- n 1) f)))))\n";

fn cfg(seed: u64) -> Config {
    Config {
        seed,
        max_steps: 50_000_000,
        timeout: Duration::from_secs(30),
        check_leaks: true,
        no_reuse: true,
        ..Config::default()
    }
}

fn codebase(defs: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap_or_else(|ds| panic!("{ds:#?}"));
    }
    c
}

/// (value or `exit N`, stdout) on success, or the first diagnostic.
fn once(c: &Codebase, expr: &str, cfg: &Config) -> Result<(String, String), Diagnostic> {
    match eval(c, expr, cfg) {
        Ok(e) => Ok((
            match e.outcome {
                EvalOutcome::Value(v) => v,
                EvalOutcome::Exited(n) => format!("exit {n}"),
            },
            e.stdout,
        )),
        Err(mut ds) => Err(ds.remove(0)),
    }
}

/// Runs `expr` under 50 seeds, with leak checks; every run must give the same result.
pub fn all_seeds(defs: &str, expr: &str) -> Result<(String, String), Diagnostic> {
    let c = codebase(defs);
    let first = once(&c, expr, &cfg(0));
    for seed in 1..50 {
        assert_eq!(
            once(&c, expr, &cfg(seed)),
            first,
            "seed {seed} differs: {expr}"
        );
    }
    first
}

fn value(defs: &str, expr: &str) -> String {
    all_seeds(defs, expr)
        .unwrap_or_else(|d| panic!("{expr}: {d:#?}"))
        .0
}

fn fault(defs: &str, expr: &str) -> Diagnostic {
    match all_seeds(defs, expr) {
        Ok(v) => panic!("{expr}: expected a fault, got {v:?}"),
        Err(d) => d,
    }
}

#[test]
fn spawn_and_await() {
    assert_eq!(
        value(
            "",
            "(scope (fn (s) (let ((t (spawn s (fn () (+ 20 22))))) (await t))))"
        ),
        "42"
    );
    assert_eq!(
        value(
            LIST,
            "(scope (fn (s) (await-all (spawn-all s (fn (x) (* x x)) (Cons 1 (Cons 2 (Cons 3 (Nil))))))))"
        ),
        "(Cons 1 (Cons 4 (Cons 9 (Nil))))"
    );
}

#[test]
fn a_scope_waits_for_tasks_nobody_awaits() {
    let r = all_seeds(
        LIST,
        "(scope (fn (s) (let ((u (spawn-n s 3 (fn () (println \"child\"))))) 7)))",
    )
    .unwrap();
    assert_eq!(r, ("7".into(), "child\nchild\nchild\n".into()));
}

#[test]
fn a_finished_task_can_be_awaited_after_its_scope() {
    assert_eq!(
        value(
            "",
            "(let ((t (scope (fn (s) (spawn s (fn () 5)))))) (await t))"
        ),
        "5"
    );
    assert_eq!(value("", "(scope (fn (s) (spawn s (fn () 1))))"), "<task>");
}

#[test]
fn nested_scopes() {
    assert_eq!(
        value(
            "",
            "(scope (fn (s) (await (spawn s (fn () (scope (fn (t) (+ 1 (await (spawn t (fn () 1)))))))))))"
        ),
        "2"
    );
}

#[test]
fn the_seed_chooses_the_interleaving() {
    let c = codebase(LIST);
    let expr = "(scope (fn (s) (let ((a (spawn s (fn () (println \"a\")))) \
                (b (spawn s (fn () (println \"b\"))))) unit)))";
    let outs: BTreeSet<String> = (0..50)
        .map(|seed| once(&c, expr, &cfg(seed)).unwrap().1)
        .collect();
    assert_eq!(outs, ["a\nb\n".to_string(), "b\na\n".to_string()].into());
    assert_eq!(once(&c, expr, &cfg(7)), once(&c, expr, &cfg(7)));
}

#[test]
fn yield_lets_other_tasks_run() {
    let c = codebase("");
    let expr = "(scope (fn (s) (let ((t (spawn s (fn () (println \"child\")))) \
                (y (yield)) (u (println \"parent\"))) unit)))";
    let outs: BTreeSet<String> = (0..50)
        .map(|seed| once(&c, expr, &cfg(seed)).unwrap().1)
        .collect();
    assert!(outs.contains("child\nparent\n"), "{outs:?}");
}

#[test]
fn spawning_into_a_finished_scope_faults() {
    let d = fault("", "(let ((s (scope (fn (s) s)))) (spawn s (fn () 1)))");
    assert_eq!(d.code, "scope.closed");
}

#[test]
fn values_holding_refs_cannot_cross() {
    let d = fault(
        "",
        "(let ((r (ref 0))) (scope (fn (s) (await (spawn s (fn () (ref-get r)))))))",
    );
    assert_eq!(d.code, "task.not_sendable");
    let d = fault(
        "",
        "(scope (fn (s) (await (spawn s (fn () (let ((r (ref 1))) (fn (u) (ref-get r))))))))",
    );
    assert_eq!(d.code, "task.not_sendable");
}

#[test]
fn too_many_tasks() {
    let c = codebase(LIST);
    let small = Config {
        max_tasks: 3,
        ..cfg(0)
    };
    let d = once(&c, "(scope (fn (s) (spawn-n s 5 (fn () unit))))", &small).unwrap_err();
    assert_eq!(d.code, "eval.too_many_tasks");
}
