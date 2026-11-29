//! The synthesized round-trip law (A8): a law that does not check is that law's failure, not
//! the whole check's, and merging what a snapshot's check stored for its laws.

mod common;

use alang_check::{CheckConfig, Scope, Status, absorb, cached, check};
use alang_store::Kind;
use common::cb;

/// `Fn` holds a function, so `eq` on it, and so its round-trip law, does not check. `Bag`'s
/// law checks and passes.
const TYPES: &str = "(namespace h)
(def fn-of (fn (n) (Fn (fn (x) (+ x n)))))
(def fn-n (fn (f) (match f ((Fn _) 0))))
(data Fn (opaque) (generate-via fn-of) (canonical-via fn-n) (Fn (-> Int Int)))
(def bag-of (fn (xs) (Bag xs)))
(def bag-items (fn (b) (match b ((Bag xs) xs))))
(data Bag (opaque) (generate-via bag-of) (canonical-via bag-items) (Bag (List Int)))
(law fine (fn (n) (eq n n)))";

fn status(rs: &[alang_check::CheckResult], name: &str) -> Status {
    rs.iter()
        .find(|r| r.property == name)
        .unwrap_or_else(|| panic!("no {name}: {rs:?}"))
        .status
}

#[test]
fn a_round_trip_law_that_does_not_check_fails_alone() {
    let mut c = cb(TYPES);
    let cfg = CheckConfig::default();
    let r = check(&mut c, &Scope::All, &cfg).unwrap();
    assert_eq!(status(&r, "h.fine"), Status::Passed);
    assert_eq!(status(&r, "h.Bag/round-trip"), Status::Passed);
    let bad = r.iter().find(|r| r.property == "h.Fn/round-trip").unwrap();
    assert_eq!(bad.status, Status::Failed);
    let fault = bad.fault.as_deref().unwrap();
    assert!(
        fault.starts_with("type.not_first_order:") && fault.contains("round-trip law"),
        "{fault}"
    );
    // By name, and from the cache alone.
    let named = check(&mut c, &Scope::Named("h.Fn".into()), &cfg).unwrap();
    assert_eq!(
        (named.len(), named[0].status),
        (1, Status::Failed),
        "{named:?}"
    );
    let known = cached(&c, "h.Fn/round-trip").unwrap();
    assert_eq!(known[0].status, Status::Failed, "{known:?}");
    // A mutation's checks report it only when they touch the type.
    let stale = check(&mut c, &Scope::Stale, &cfg).unwrap();
    assert!(stale.is_empty(), "{stale:?}");
    let other = check(&mut c, &Scope::touched([(Kind::Law, "h.fine")]), &cfg).unwrap();
    assert!(
        other.iter().all(|r| r.property != "h.Fn/round-trip"),
        "{other:?}"
    );
    let touched = check(&mut c, &Scope::touched([(Kind::Data, "h.Fn")]), &cfg).unwrap();
    assert_eq!(status(&touched, "h.Fn/round-trip"), Status::Failed);
    // The strict listing says why.
    let e = c.via_laws().unwrap_err();
    assert_eq!(e.code, "type.not_first_order", "{e:?}");
}

#[test]
fn a_snapshot_check_merges_its_laws_and_a_broken_one_does_not_fail_the_merge() {
    let mut c = cb(TYPES);
    let mut snap = c.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    check(&mut snap, &Scope::All, &CheckConfig::default()).unwrap();
    let delta = snap.cache_rows().unwrap().since(&before);
    // Only the law that checked was stored, so only it is carried.
    assert_eq!(delta.laws.len(), 1, "{:?}", delta.laws);
    assert_eq!(delta.laws[0].display_name, "h.Bag/round-trip");
    absorb(&mut c, &delta).unwrap();
    // The image has the snapshot's law: its member and its dependencies.
    let rows = c.cache_rows().unwrap();
    assert_eq!(rows.laws, delta.laws);
    assert_eq!(cached(&c, "h.Bag").unwrap()[0].status, Status::Passed);
    // A delta's law no merged row is about is not stored.
    let mut c2 = cb(TYPES);
    let mut lone = delta.clone();
    lone.checks.clear();
    lone.counterexamples.clear();
    lone.proofs.clear();
    absorb(&mut c2, &lone).unwrap();
    assert!(c2.cache_rows().unwrap().laws.is_empty());
}
