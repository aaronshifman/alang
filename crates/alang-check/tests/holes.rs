//! Typed holes (TH1): a property over code with holes is `unchecked` with the note "has holes",
//! never run, proved or counted as passed.

mod common;

use std::time::Duration;

use alang_check::adequacy::{AdequacyConfig, adequacy};
use alang_check::prove::ProveConfig;
use alang_check::{CheckConfig, CheckResult, Scope, Status, cached, cached_all, check};
use alang_interp::Config;
use alang_store::Codebase;
use common::cb;

const HAS_HOLES: &str = "has holes";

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

fn check_all(c: &mut Codebase) -> Vec<CheckResult> {
    check(c, &Scope::All, &generous()).unwrap()
}

fn find<'a>(rs: &'a [CheckResult], name: &str) -> &'a CheckResult {
    rs.iter()
        .find(|r| r.property == name)
        .unwrap_or_else(|| panic!("no {name}: {rs:?}"))
}

fn assert_has_holes(rs: &[CheckResult], name: &str) {
    let r = find(rs, name);
    assert_eq!(r.status, Status::Unchecked, "{r:?}");
    assert_eq!(r.fault.as_deref(), Some(HAS_HOLES), "{r:?}");
    assert!(r.evidence.is_none() && r.proof.is_none(), "{r:?}");
}

const HOLED_SPEC: &str =
    "(spec f : (-> Int Int) (prop p (fn (x) (eq (f x) x)))) (def f : (-> Int Int) (fn (x) ?))";

#[test]
fn properties_of_a_definition_with_holes_are_skipped() {
    let mut c = cb(HOLED_SPEC);
    assert_has_holes(&check_all(&mut c), "f/p");
    // Every scope says the same, and nothing was recorded: it never counts as passed.
    assert_has_holes(&check(&mut c, &Scope::Stale, &generous()).unwrap(), "f/p");
    assert_has_holes(&cached(&c, "f").unwrap(), "f/p");
    assert_has_holes(&cached_all(&c).unwrap(), "f/p");
}

#[test]
fn properties_of_a_definition_reaching_holes_are_skipped() {
    let mut c = cb("(def g : (-> Int Int) (fn (x) ?)) (def f (fn (x) (g x)))\n\
         (spec f : (-> Int Int) (prop p (fn (x) (eq (f x) x))))");
    assert_has_holes(&check_all(&mut c), "f/p");
}

#[test]
fn laws_over_code_with_holes_are_skipped() {
    let mut c = cb("(def f : (-> Int Int) (fn (x) ?)) (law l (fn (x) (eq (f x) (f x))))");
    assert_has_holes(&check_all(&mut c), "l");
}

#[test]
fn filling_the_hole_lets_the_property_run() {
    let mut c = cb(HOLED_SPEC);
    assert_has_holes(&check_all(&mut c), "f/p");
    c.fill("f", "1", "x").unwrap();
    assert_eq!(find(&check_all(&mut c), "f/p").status, Status::Passed);
}

/// Hole rows don't follow a data type to its via functions, so these run, reach the hole and
/// fault `eval.hole`: that is "has holes" too, never a failure.
#[test]
fn a_holed_generate_via_is_unchecked_not_failed() {
    let mut c = cb("(def mk : (-> Int Bag) (fn (n) ?))\n\
         (data Bag (opaque) (generate-via mk) (Bag Int))\n\
         (law l (fn (b) (eq (the Bag b) b)))");
    let rs = check_all(&mut c);
    assert_has_holes(&rs, "l");
    // Not remembered as a counterexample either: nothing failed.
    let l = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == "l")
        .unwrap();
    assert!(c.counterexamples(l.member).unwrap().is_empty());
}

#[test]
fn a_holed_canonical_via_is_unchecked_not_failed() {
    let mut c = cb("(def items : (-> Bag Int) (fn (b) ?))\n\
         (data Bag (canonical-via items) (Bag Int))\n\
         (law l (fn (b) (eq (the Bag b) (Bag 0))))");
    assert_has_holes(&check_all(&mut c), "l");
}

/// The round-trip law (A8) uses both via functions, so it reaches the hole and is skipped
/// without running.
#[test]
fn a_round_trip_law_over_holed_via_functions_is_skipped() {
    let mut c = cb("(def bag-of : (-> (List Int) Bag) (fn (xs) (Bag xs)))\n\
         (def bag-items : (-> Bag (List Int)) (fn (b) ?))\n\
         (data Bag (opaque) (generate-via bag-of) (canonical-via bag-items) (Bag (List Int)))");
    assert_has_holes(&check_all(&mut c), "Bag/round-trip");
}

// As crates/alang-check/tests/conforms.rs STORE, with a hole in the handler's helper.
const STORE: &str = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int)))\n\
  (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v))))))\n\
(def lookup : (-> Int (List (Pair Int Int)) (Option Int)) (fn (k xs) ?))\n\
(def with-memory-store (fn (th) ((handle (th unit)\n\
   (put (k v resume) (fn (s) ((resume unit) (Cons (Pair k v) s))))\n\
   (get (k resume) (fn (s) ((resume (lookup k s)) s)))\n\
   (return (x) (fn (s) x))) (Nil))))\n\
(conforms with-memory-store Store)";

#[test]
fn conformance_rows_over_a_handler_with_holes_are_skipped() {
    let mut c = cb(STORE);
    assert_has_holes(&check_all(&mut c), "with-memory-store/put-get");
    let by_effect = check(&mut c, &Scope::Named("Store".into()), &generous()).unwrap();
    assert_has_holes(&by_effect, "with-memory-store/put-get");
}

#[test]
fn conformance_rows_of_an_effect_law_with_holes_are_skipped() {
    let mut c = cb(
        "(def same : (-> (Option Int) (Option Int) Bool) (fn (a b) ?))\n\
         (effect Cell (put : (-> Int Unit)) (get : (-> Unit Int))\n\
           (law put-get (fn (v) (do (put v) (same (Some (get unit)) (Some v))))))\n\
         (def with-cell (fn (th) ((handle (th unit)\n\
            (put (v resume) (fn (s) ((resume unit) v)))\n\
            (get (u resume) (fn (s) ((resume s) s)))\n\
            (return (x) (fn (s) x))) 0)))\n\
         (conforms with-cell Cell)",
    );
    assert_has_holes(&check_all(&mut c), "with-cell/put-get");
}

/// `prove` says the same, and never starts the solver for it.
#[test]
fn prove_skips_code_with_holes_without_a_solver() {
    let dir = tempfile::Builder::new().prefix("th1-").tempdir().unwrap();
    let marker = dir.path().join("started");
    let script = dir.path().join("fake-z3");
    std::fs::write(
        &script,
        format!(
            "#!/bin/sh\ntouch '{}'\necho 'Z3 version 4.8.0 - 64 bit'\n",
            marker.display()
        ),
    )
    .unwrap();
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    let mut c = cb(&format!(
        "{HOLED_SPEC}\n(law l (fn (x) (eq (f x) (f x))))\n\
         (def mk : (-> Int Bag) (fn (n) ?))\n\
         (data Bag (opaque) (generate-via mk) (Bag Int))\n\
         (law via (fn (b) (eq (the Bag b) b)))"
    ));
    let cfg = CheckConfig {
        prove: Some(ProveConfig {
            solver: Some(script.to_str().unwrap().into()),
            time: Duration::from_secs(5),
            ..ProveConfig::default()
        }),
        ..generous()
    };
    let rs = check(&mut c, &Scope::All, &cfg).unwrap();
    for name in ["f/p", "l", "via"] {
        assert_has_holes(&rs, name);
    }
    assert!(
        !marker.exists(),
        "prove started the solver for code with holes"
    );
    // The control: the same config over a hole-free spec does start it.
    let mut whole = cb(
        "(spec g : (-> Int Int) (prop p (fn (x) (eq (g x) x)))) (def g : (-> Int Int) (fn (x) x))",
    );
    check(&mut whole, &Scope::All, &cfg).unwrap();
    assert!(marker.exists(), "prove never started the solver");
}

#[test]
fn adequacy_refuses_a_subject_with_holes() {
    let mut c = cb(HOLED_SPEC);
    let e = adequacy(&mut c, "f", None, &AdequacyConfig::default()).unwrap_err();
    assert_eq!(e.code, "check.needs_work", "{e:?}");
    assert!(e.message.contains("has holes"), "{e:?}");
}
