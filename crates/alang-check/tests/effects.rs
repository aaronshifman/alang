use std::time::Duration;

use alang_check::{CheckConfig, Scope, Status, check};
use alang_interp::Config;
use alang_store::Codebase;

/// The default config with generous deadlines (as in `tests/check.rs`), so that a slow machine
/// never turns a verdict into `Unchecked`.
fn generous() -> CheckConfig {
    let d = CheckConfig::default();
    CheckConfig {
        time: Duration::from_secs(60),
        trial: Config {
            timeout: Duration::from_secs(30),
            ..d.trial
        },
        ..d
    }
}

fn run(c: &mut Codebase, scope: Scope) -> Vec<alang_check::CheckResult> {
    check(c, &scope, &generous()).unwrap()
}

#[test]
fn an_async_property_runs_deterministically() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(law conc (fn (x) (eq (scope (fn (s) (await (spawn (fn () (+ x 1)) s)))) (+ x 1))))")
        .unwrap();
    let a = run(&mut c, Scope::Named("conc".into()));
    assert_eq!(a[0].status, Status::Passed, "{a:?}");
    let b = run(&mut c, Scope::Named("conc".into()));
    assert_eq!((a[0].status, a[0].trials), (b[0].status, b[0].trials));
}

#[test]
fn a_property_with_local_state_runs() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(law cell (fn (x) (let ((r (ref x))) (let ((u (ref-set! (+ x 1) r))) (eq (ref-get r) (+ x 1))))))")
        .unwrap();
    let r = run(&mut c, Scope::Named("cell".into()));
    assert_eq!(r[0].status, Status::Passed, "{r:?}");
}

#[test]
fn an_effectful_implementation_is_reported_not_run() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(spec f : (-> Int Int) (prop same (fn (x) (eq (f x) (f x)))))\n\
         (def f (fn (x) (let ((u (println \"f\"))) x)))",
    )
    .unwrap();
    let r = run(&mut c, Scope::Named("f".into()));
    assert_eq!(r[0].status, Status::Effectful, "{r:?}");
    assert_eq!(r[0].status.as_str(), "effectful");
    assert_eq!(r[0].trials, 0);
    let fault = r[0].fault.as_deref().unwrap_or_default();
    assert!(fault.starts_with("spec.effectful_property"), "{fault}");
    // Never cached: once the implementation is pure again, the property runs.
    c.update("f", "(def f (fn (x) x))").unwrap();
    let r = run(&mut c, Scope::Named("f".into()));
    assert_eq!(r[0].status, Status::Passed, "{r:?}");
}

#[test]
fn stale_checks_skip_an_effectful_property() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(spec f : (-> Int Int) (prop same (fn (x) (eq (f x) (f x)))))\n\
         (def f (fn (x) (let ((u (println \"f\"))) x)))",
    )
    .unwrap();
    // As for `type_mismatch`, `todo` lists it; a stale check does not run it.
    assert!(run(&mut c, Scope::Stale).is_empty());
}

#[test]
fn an_implementation_whose_evaluation_prints_is_reported_not_run() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(spec f : (-> Int Int) (prop same (fn (x) (eq (f x) (f x)))))\n\
         (def f (let ((u (println \"x\"))) (fn (x) (+ x 0))))",
    )
    .unwrap();
    let r = run(&mut c, Scope::Named("f".into()));
    assert_eq!((r[0].status, r[0].trials), (Status::Effectful, 0), "{r:?}");
}
