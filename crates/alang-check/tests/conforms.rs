//! Conformance rows (V8 §3, §6): plain laws `H/L`, run by `check` like any other, and selected
//! by their handler's or their effect's name.

mod common;

use std::time::Duration;

use alang_check::adequacy::{AdequacyConfig, adequacy};
use alang_check::{CheckConfig, CheckResult, Evidence, Scope, Status, check};
use alang_interp::Config;
use alang_store::{Codebase, Kind};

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

// The same text as crates/alang-store/tests/conforms.rs STORE (test crates share no modules).
const STORE: &str = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int)))\n\
  (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))\n\
  (law get-get (fn (k) (eq (get k) (get k)))))\n\
(data (List a) (Nil) (Cons a (List a)))\n\
(def lookup (fn (k xs) (match xs ((Nil) (None)) ((Cons (Pair j v) r) (if (eq j k) (Some v) (lookup k r))))))\n\
(def with-memory-store (fn (th) ((handle (th unit)\n\
   (put (k v resume) (fn (s) ((resume unit) (Cons (Pair k v) s))))\n\
   (get (k resume) (fn (s) ((resume (lookup k s)) s)))\n\
   (return (x) (fn (s) x))) (Nil))))";

/// A store that drops every `put`.
const FORGETFUL: &str = "(def with-forgetful-store (fn (th) ((handle (th unit)\n\
   (put (k v resume) (fn (s) ((resume unit) s)))\n\
   (get (k resume) (fn (s) ((resume (lookup k s)) s)))\n\
   (return (x) (fn (s) x))) (Nil))))";

fn names(r: &[CheckResult]) -> Vec<&str> {
    r.iter().map(|c| c.property.as_str()).collect()
}

#[test]
fn a_correct_handler_conforms() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let r = check(&mut cb, &Scope::All, &generous()).unwrap();
    assert_eq!(
        names(&r),
        ["with-memory-store/get-get", "with-memory-store/put-get"],
        "{r:?}"
    );
    assert!(r.iter().all(|c| c.status == Status::Passed), "{r:?}");
}

#[test]
fn a_forgetful_handler_gets_a_counterexample() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n{FORGETFUL}")).unwrap();
    // A conformance that fails its check is stored all the same: `check` reports it.
    cb.define("(conforms with-forgetful-store Store)").unwrap();
    let put_get = Scope::Named("with-forgetful-store/put-get".into());
    let r = check(&mut cb, &put_get, &generous()).unwrap();
    assert_eq!(r[0].status, Status::Failed, "{r:?}");
    // `k` and `v`, shrunk.
    assert_eq!(r[0].counterexample.as_ref().unwrap().len(), 2, "{r:?}");
    let get_get = Scope::Named("with-forgetful-store/get-get".into());
    let r = check(&mut cb, &get_get, &generous()).unwrap();
    assert_eq!(r[0].status, Status::Passed, "{r:?}");
}

#[test]
fn results_are_cached_per_handler_and_law() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!(
        "{STORE}\n{FORGETFUL}\n(conforms with-memory-store Store)\n\
         (conforms with-forgetful-store Store)"
    ))
    .unwrap();
    let a = check(&mut cb, &Scope::All, &generous()).unwrap();
    let b = check(&mut cb, &Scope::All, &generous()).unwrap();
    assert_eq!(a.len(), 4, "{a:?}");
    let key = |v: &[CheckResult]| {
        v.iter()
            .map(|c| (c.property.clone(), c.status, c.seed, c.trials))
            .collect::<Vec<_>>()
    };
    assert_eq!(key(&a), key(&b));
    // Nothing is left to run.
    let stale = check(&mut cb, &Scope::Stale, &generous()).unwrap();
    assert!(stale.is_empty(), "{stale:?}");
}

#[test]
fn checking_an_effect_by_name_runs_its_conformances() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!(
        "{STORE}\n{FORGETFUL}\n(conforms with-memory-store Store)\n\
         (conforms with-forgetful-store Store)"
    ))
    .unwrap();
    let r = check(&mut cb, &Scope::Named("Store".into()), &generous()).unwrap();
    assert_eq!(
        names(&r),
        [
            "with-forgetful-store/get-get",
            "with-forgetful-store/put-get",
            "with-memory-store/get-get",
            "with-memory-store/put-get"
        ],
        "{r:?}"
    );
}

#[test]
fn checking_a_handler_by_name_runs_its_conformances() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!(
        "{STORE}\n{FORGETFUL}\n(conforms with-memory-store Store)\n\
         (conforms with-forgetful-store Store)"
    ))
    .unwrap();
    let r = check(
        &mut cb,
        &Scope::Named("with-memory-store".into()),
        &generous(),
    )
    .unwrap();
    assert_eq!(
        names(&r),
        ["with-memory-store/get-get", "with-memory-store/put-get"],
        "{r:?}"
    );
}

#[test]
fn touching_the_handler_or_the_effect_reports_its_conformances() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    check(&mut cb, &Scope::All, &generous()).unwrap();
    // Cached now: only a scope that reports known results shows them.
    let stale = check(&mut cb, &Scope::Stale, &generous()).unwrap();
    assert!(stale.is_empty(), "{stale:?}");
    for touched in [
        Scope::touched([(Kind::Term, "with-memory-store")]),
        Scope::touched([(Kind::Effect, "Store")]),
    ] {
        let r = check(&mut cb, &touched, &generous()).unwrap();
        assert_eq!(
            names(&r),
            ["with-memory-store/get-get", "with-memory-store/put-get"],
            "{touched:?}: {r:?}"
        );
    }
    let other = check(
        &mut cb,
        &Scope::touched([(Kind::Term, "lookup")]),
        &generous(),
    )
    .unwrap();
    assert!(other.is_empty(), "{other:?}");
}

#[test]
fn effect_laws_never_run_on_their_own() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    let r = check(&mut cb, &Scope::All, &generous()).unwrap();
    assert!(r.is_empty(), "{r:?}");
}

#[test]
fn mutating_the_handler_kills_mutants_of_a_conformance() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let cfg = AdequacyConfig {
        check: generous(),
        time: Duration::from_secs(120),
        ..AdequacyConfig::default()
    };
    let a = adequacy(
        &mut cb,
        "with-memory-store/put-get",
        Some("with-memory-store"),
        &cfg,
    )
    .unwrap();
    assert_eq!(a.subject, "with-memory-store", "{a:#?}");
    assert!(a.killed > 0, "{a:#?}");
}

#[test]
fn checking_an_effect_with_laws_but_no_conformance_says_how_to_add_one() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(STORE).unwrap();
    let e = check(&mut cb, &Scope::Named("Store".into()), &generous()).unwrap_err();
    assert_eq!(e.code, "store.not_found", "{e:?}");
    let hint = e.hint.as_deref().unwrap_or_default();
    assert!(
        hint.contains("(conforms HANDLER Store) adds rows that check Store's laws"),
        "{hint}"
    );
    // Once a handler conforms, `check Store` runs its rows.
    cb.define("(conforms with-memory-store Store)").unwrap();
    let r = check(&mut cb, &Scope::Named("Store".into()), &generous()).unwrap();
    assert_eq!(r.len(), 2, "{r:?}");
}

#[test]
fn a_prop_that_handles_its_subjects_effect_is_pure() {
    // V8 §4: the subject's Store is handled inside the property, so it is no property effect.
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!(
        "{STORE}\n\
         (spec save : (-> Int (! [Store] Unit))\n\
           (prop roundtrip (fn (d) (eq (with-memory-store (fn () (do (save d) (get 0)))) (Some d)))))\n\
         (def save (fn (d) (put 0 d)))"
    ))
    .unwrap();
    let r = check(&mut cb, &Scope::Named("save".into()), &generous()).unwrap();
    assert_eq!(r[0].status, Status::Passed, "{r:?}");
}

#[test]
fn a_subject_with_io_still_makes_its_prop_effectful() {
    // Handling Store does not launder io: the implementation's io still counts. (A spec naming
    // io is refused outright, `spec.effectful_property`; here the spec leaves effects open.)
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!(
        "{STORE}\n\
         (spec save : (-> Int Unit)\n\
           (prop roundtrip (fn (d) (eq (with-memory-store (fn () (do (save d) (get 0)))) (Some d)))))\n\
         (def save (fn (d) (do (println \"s\") (put 0 d))))"
    ))
    .unwrap();
    // As `alang-check/tests/effects.rs` `an_effectful_implementation_is_reported_not_run`.
    let r = check(&mut cb, &Scope::Named("save".into()), &generous()).unwrap();
    assert_eq!(r[0].status, Status::Effectful, "{r:?}");
    let fault = r[0].fault.as_deref().unwrap_or_default();
    assert!(fault.starts_with("spec.effectful_property"), "{fault}");
    assert!(!fault.contains("Store"), "{fault}");
}

#[test]
fn an_implementation_whose_effect_the_prop_leaves_unhandled_hints_at_a_model_handler() {
    let mut cb = Codebase::open_in_memory().unwrap();
    // The spec leaves effects open; the implementation's Store reaches the property unhandled.
    cb.define(&format!(
        "{STORE}\n(conforms with-memory-store Store)\n\
         (spec save : (-> Int Unit) (prop p (fn (d) (eq (save d) unit))))\n\
         (def save (fn (d) (put 0 d)))"
    ))
    .unwrap();
    let r = check(&mut cb, &Scope::Named("save".into()), &generous()).unwrap();
    assert_eq!(r[0].status, Status::Effectful, "{r:?}");
    let fault = r[0].fault.as_deref().unwrap_or_default();
    assert!(fault.starts_with("type.unhandled_effect"), "{fault}");
    assert!(fault.contains("(with-memory-store (fn () …))"), "{fault}");
}

#[test]
fn a_tail_resumptive_handler_is_proved_to_conform() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(effect Tag (tag : (-> Int Int)) (law same-tag (fn (x) (eq (tag x) (tag x)))))\n\
         (def with-double (fn (th) (handle (th unit) (tag (n k) (k (* 2 n))))))\n\
         (conforms with-double Tag)",
    )
    .unwrap();
    let p = alang_check::prove::prove_one(&mut cb, "with-double/same-tag", common::cfg());
    assert_eq!(p.status, alang_check::ProofStatus::Proved, "{p:?}");
}

#[test]
fn a_state_threading_handler_is_not_attempted() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{STORE}\n(conforms with-memory-store Store)"))
        .unwrap();
    let p = alang_check::prove::prove_one(&mut cb, "with-memory-store/put-get", common::cfg());
    assert_eq!(p.status, alang_check::ProofStatus::NotAttempted, "{p:?}");
    assert!(
        p.reason.as_deref().unwrap_or("").contains("handler"),
        "{p:?}"
    );
}

#[test]
fn an_eliminated_handler_binds_each_argument_to_its_parameter() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(effect Sub (sub : (-> Int Int Int)) (law minus (fn (a b) (eq (sub a b) (- a b)))))\n\
         (def with-minus (fn (th) (handle (th unit) (sub (x y k) (k (- x y))))))\n\
         (def with-flipped (fn (th) (handle (th unit) (sub (x y k) (k (- y x))))))\n\
         (conforms with-minus Sub)\n\
         (conforms with-flipped Sub)",
    )
    .unwrap();
    let p = alang_check::prove::prove_one(&mut cb, "with-minus/minus", common::cfg());
    assert_eq!(p.status, alang_check::ProofStatus::Proved, "{p:?}");
    let p = alang_check::prove::prove_one(&mut cb, "with-flipped/minus", common::cfg());
    assert_eq!(p.status, alang_check::ProofStatus::Refuted, "{p:?}");
}

#[test]
fn an_eliminated_handler_applies_its_return_clause_to_the_result() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(effect Tag (tag : (-> Int Int)) (law same-tag (fn (x) (eq (tag x) (tag x)))))\n\
         (def with-id (fn (th) (handle (th unit) (tag (n k) (k n)) (return (b) (not (not b))))))\n\
         (def with-not (fn (th) (handle (th unit) (tag (n k) (k n)) (return (b) (not b)))))\n\
         (conforms with-id Tag)\n\
         (conforms with-not Tag)",
    )
    .unwrap();
    let p = alang_check::prove::prove_one(&mut cb, "with-id/same-tag", common::cfg());
    assert_eq!(p.status, alang_check::ProofStatus::Proved, "{p:?}");
    let p = alang_check::prove::prove_one(&mut cb, "with-not/same-tag", common::cfg());
    assert_eq!(p.status, alang_check::ProofStatus::Refuted, "{p:?}");
}

#[test]
fn a_scenario_over_a_model_handler_is_an_ordinary_property() {
    // A repository over Store: the scenario (save a list of pairs, then read one key back) runs
    // under the model handler, so the property is pure and checked like any other.
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!(
        "{STORE}\n\
         (def last-for (fn (k xs) (match xs ((Nil) (None))\n\
           ((Cons (Pair j v) r) (match (last-for k r) ((None) (if (eq j k) (Some v) (None))) ((Some w) (Some w)))))))\n\
         (spec save-all : (-> (List (Pair Int Int)) (! [Store] Unit))\n\
           (prop last-write-wins (fn (xs k)\n\
             (eq (with-memory-store (fn () (do (save-all xs) (get k)))) (last-for k xs)))))\n\
         (def save-all (fn (xs) (match xs ((Nil) unit) ((Cons (Pair k v) r) (do (put k v) (save-all r))))))"
    ))
    .unwrap();
    let r = check(&mut cb, &Scope::Named("save-all".into()), &generous()).unwrap();
    assert_eq!(names(&r), ["save-all/last-write-wins"], "{r:?}");
    assert_eq!(r[0].status, Status::Passed, "{r:?}");
    assert!(
        matches!(
            r[0].evidence,
            Some(Evidence::Sampled | Evidence::Exhaustive { .. } | Evidence::Proved)
        ),
        "{r:?}"
    );
}
