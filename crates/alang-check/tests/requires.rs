//! `requires` rows filter a spec property's inputs (V6 A3, A4).

mod common;

use std::time::Duration;

use alang_check::prove::{attempt_one, prove_one};
use alang_check::{CheckConfig, CheckResult, Evidence, ProofStatus, Scope, Status, check};
use alang_interp::Config;
use alang_store::Codebase;
use common::{cb, cfg};

/// The default config with generous deadlines, so that a slow machine never turns a verdict
/// into `Unchecked`.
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

fn run(c: &mut Codebase, name: &str) -> CheckResult {
    check(c, &Scope::Named(name.into()), &generous())
        .unwrap()
        .into_iter()
        .find(|r| r.property == name)
        .unwrap()
}

#[test]
fn generated_inputs_are_filtered_by_requires() {
    // Without the requires, b = 0 faults (division by zero). (Not the plan's `(<= (abs (quot a
    // b)) (abs a))`, which the smallest Int refutes: its `abs` wraps.)
    let mut c = cb("(def quot (fn (a b) (/ a b)))
(spec quot : (-> Int Int Int) (requires nonzero (fn (a b) (not (eq b 0))))
  (prop defined (fn (a b) (eq (quot a b) (quot a b)))))");
    let r = run(&mut c, "quot/defined");
    assert_eq!(r.status, Status::Passed, "{r:?}");
    assert!(r.discarded.unwrap() > 0, "{r:?}");
    let mut c = cb("(def quot (fn (a b) (/ a b)))
(spec quot : (-> Int Int Int) (prop defined (fn (a b) (eq (quot a b) (quot a b)))))");
    let r = run(&mut c, "quot/defined");
    assert_eq!(r.status, Status::Failed, "without the requires: {r:?}");
}

#[test]
fn an_unsatisfiable_requires_is_vacuous() {
    let mut c = cb("(def id (fn (n) n))
(spec id : (-> Int Int) (requires never (fn (n) false)) (prop same (fn (n) (eq (id n) n))))");
    let r = run(&mut c, "id/same");
    assert!(
        r.warnings
            .iter()
            .any(|w| w.code == "check.vacuous" && w.message.contains("held in 0")),
        "{r:?}"
    );
}

#[test]
fn a_property_not_calling_the_subject_on_its_inputs_is_not_filtered() {
    let mut c = cb("(def quot (fn (a b) (/ a b)))
(spec quot : (-> Int Int Int) (requires nonzero (fn (a b) (not (eq b 0))))
  (prop swapped (fn (a b) (<= (abs (quot b a)) (abs b)))))");
    let r = run(&mut c, "quot/swapped");
    assert_ne!(
        r.status,
        Status::Passed,
        "a = 0 still divides by zero: {r:?}"
    );
    assert_eq!(r.discarded, None);
}

#[test]
fn a_failure_satisfies_the_requires() {
    // Fails for every b > 1 that the requires lets through; never for b = 0 (filtered).
    let mut c = cb("(def quot (fn (a b) (/ a b)))
(spec quot : (-> Int Int Int) (requires nonzero (fn (a b) (not (eq b 0))))
  (prop same (fn (a b) (eq (quot a b) a))))");
    let r = run(&mut c, "quot/same");
    assert_eq!(r.status, Status::Failed, "{r:?}");
    let cx = r.counterexample.clone().unwrap();
    assert_ne!(cx[1], "0", "{r:?}");
    assert!(
        r.fault.is_none(),
        "a plain false, not a division by zero: {r:?}"
    );
}

#[test]
fn a_filtered_property_is_proved_under_its_requires() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // INT_MIN - 1 wraps, so without the requires this is false.
    let mut c = cb("(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))) (prop smaller (fn (n) (< (pred n) n))))");
    let p = prove_one(&mut c, "pred/smaller", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}

#[test]
fn a_users_own_precondition_still_counts_under_a_guard() {
    let mut c = cb("(def id (fn (n) n))
(spec id : (-> Int Int) (requires any (fn (n) true))
  (prop rare (fn (n) (if (eq n 123456) (eq (id n) n) true)))
  (prop rare-let (fn (n) (let ((m n)) (if (eq m 123456) (eq (id n) m) true)))))");
    for p in ["id/rare", "id/rare-let"] {
        let r = run(&mut c, p);
        assert!(r.discarded.unwrap() > 0, "{r:?}");
        assert!(
            r.warnings.iter().any(|w| w.code == "check.vacuous"),
            "{r:?}"
        );
    }
}

#[test]
fn every_requires_row_filters() {
    let mut c = cb("(def quot (fn (a b) (/ a b)))
(spec quot : (-> Int Int Int)
  (requires nonzero (fn (a b) (not (eq b 0))))
  (requires nonneg (fn (a b) (>= a 0)))
  (prop sign (fn (a b) (if (> b 0) (>= (quot a b) 0) (<= (quot a b) 0)))))");
    let r = run(&mut c, "quot/sign");
    assert_eq!(r.status, Status::Passed, "{r:?}");
    assert!(r.discarded.unwrap() > 0, "{r:?}");
}

/// V5.1 R8: the solver checks that a guarded property's requires can hold before it reports
/// `proved`. A property whose rows can never hold (all at once) proves nothing: `vacuous`,
/// never cached.
#[test]
fn a_requires_that_never_holds_is_vacuous_never_proved() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    for src in [
        // Not constant-folded anywhere: the solver has to see that it is false.
        "(def f (fn (n) n))
(spec f : (-> Int Int)
  (requires never (fn (n) (< n (- n 0))))
  (prop up (fn (n) (> (f n) n))))",
        // A literal `false` row.
        "(def f (fn (n) n))
(spec f : (-> Int Int) (requires never (fn (n) false)) (prop up (fn (n) (> (f n) n))))",
        // Each row can hold, but not both at once.
        "(def f (fn (n) n))
(spec f : (-> Int Int)
  (requires neg (fn (n) (< n 0)))
  (requires pos (fn (n) (> n 0)))
  (prop up (fn (n) (> (f n) n))))",
    ] {
        let mut c = cb(src);
        let p = attempt_one(&mut c, "f/up", cfg());
        assert_eq!(p.status, ProofStatus::Vacuous, "{src}: {p:?}");
        assert_eq!(p.reason.as_deref(), Some("requires never holds"), "{src}");
        let p = prove_one(&mut c, "f/up", cfg());
        assert_eq!(p.status, ProofStatus::Vacuous, "{src}: {p:?}");
        let f = c.current_member(alang_store::Kind::Term, "f").unwrap();
        let up = c
            .props()
            .unwrap()
            .into_iter()
            .find(|p| p.name == "f/up")
            .unwrap();
        assert_eq!(c.proof_record(up.member, f).unwrap(), None, "never cached");
    }
}

#[test]
fn a_requires_that_can_hold_still_proves() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int)
  (requires pos (fn (n) (> n 0)))
  (prop smaller (fn (n) (< (pred n) n))))");
    let p = prove_one(&mut c, "pred/smaller", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.reason, None);
}

/// V5.1 R8 (D4): a proof whose guard check was undecided stands, with a note, but isn't
/// cached: the next `--prove` decides the guard again, and caches the proof once it does.
#[test]
fn a_proof_with_an_undecided_guard_is_not_cached() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int)
  (requires pos (fn (n) (> n 0)))
  (prop smaller (fn (n) (< (pred n) n))))");
    let pred = c.current_member(alang_store::Kind::Term, "pred").unwrap();
    let smaller = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == "pred/smaller")
        .unwrap();
    let undecided = alang_check::prove::ProveConfig {
        force_guard_undecided: true,
        ..cfg()
    };
    let p = prove_one(&mut c, "pred/smaller", undecided);
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(
        p.reason.as_deref(),
        Some("could not check that the requires can hold (forced for a test)")
    );
    assert_eq!(c.proof_record(smaller.member, pred).unwrap(), None);
    let r = run(&mut c, "pred/smaller");
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
    let p = prove_one(&mut c, "pred/smaller", cfg());
    assert_eq!((p.status, p.reason), (ProofStatus::Proved, None));
    assert!(c.proof_record(smaller.member, pred).unwrap().is_some());
}

/// V5.1 R8: through `check` with `prove`, a vacuous proof keeps sampling's evidence, and
/// forgets another solver's proof row (A15) rather than keeping it.
#[test]
fn a_vacuous_proof_keeps_sampled_evidence_and_forgets_another_solvers_row() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let src = "(def f (fn (n) n))
(spec f : (-> Int Int)
  (requires neg (fn (n) (< n 0)))
  (requires pos (fn (n) (> n 0)))
  (prop up (fn (n) (> (f n) n))))";
    let proving = CheckConfig {
        prove: Some(cfg()),
        ..generous()
    };
    let mut c = cb(src);
    let r = check(&mut c, &Scope::Named("f/up".into()), &proving)
        .unwrap()
        .into_iter()
        .find(|r| r.property == "f/up")
        .unwrap();
    assert_eq!(
        r.proof.as_ref().unwrap().status,
        ProofStatus::Vacuous,
        "{r:?}"
    );
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.evidence, Some(Evidence::Sampled), "{r:?}");

    // Another solver's row (forged, as an older alang would have stored it) is proved again,
    // found vacuous, and forgotten.
    let mut c = cb(src);
    let f = c.current_member(alang_store::Kind::Term, "f").unwrap();
    let up = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == "f/up")
        .unwrap()
        .member;
    c.record_proof(&alang_store::ProofRecord {
        prop: up,
        implementation: f,
        method: "smt".into(),
        solver: "z3 0".into(),
        encoding: alang_smt::ENCODING_VERSION,
        assumptions: "[]".into(),
    })
    .unwrap();
    let r = check(&mut c, &Scope::Named("f/up".into()), &proving)
        .unwrap()
        .into_iter()
        .find(|r| r.property == "f/up")
        .unwrap();
    assert_eq!(
        r.proof.as_ref().unwrap().status,
        ProofStatus::Vacuous,
        "{r:?}"
    );
    assert_eq!(c.proof_record(up, f).unwrap(), None, "forgotten");
}
