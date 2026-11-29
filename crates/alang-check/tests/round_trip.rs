//! The synthesized round-trip law (A8): a law that does not check is that law's failure, not
//! the whole check's, and merging what a snapshot's check stored for its laws.

mod common;

use alang_check::{CheckConfig, Scope, Status, absorb, cached, check};
use alang_store::{Codebase, Kind};
use common::cb;

/// `Fn` holds a function and is compared through its Int id (Task 12b), so its round-trip law
/// checks and passes: `(fn-of (fn-n v))` builds another callback with v's id. `Bag`'s law
/// checks and passes too.
const TYPES: &str = "(namespace h)
(def fn-of (fn (n) (Fn n (fn (x) (+ x n)))))
(def fn-n (fn (f) (match f ((Fn n _) n))))
(data Fn (opaque) (generate-via fn-of) (canonical-via fn-n) (Fn Int (-> Int Int)))
(def bag-of (fn (xs) (Bag xs)))
(def bag-items (fn (b) (match b ((Bag xs) xs))))
(data Bag (opaque) (generate-via bag-of) (canonical-via bag-items) (Bag (List Int)))
(law fine (fn (n) (eq n n)))";

/// `cb(TYPES)` with `Fn`'s round-trip law broken. Define time refuses every option that makes
/// a law not check, so the image is forged: `h.fn-n` is renamed behind the store's back, as a
/// checker bug might leave it, and the law names a definition that is not there.
fn broken() -> Codebase {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!("alang-round-trip-{}-{n}.db", std::process::id()));
    let _ = std::fs::remove_file(&path);
    let mut c = Codebase::open(&path).unwrap();
    c.define(common::BASE).unwrap();
    c.define(TYPES).unwrap();
    drop(c);
    let conn = rusqlite::Connection::open(&path).unwrap();
    let n = conn
        .execute(
            "UPDATE names SET name = 'h.fn-n-gone' WHERE kind = 'term' AND name = 'h.fn-n'",
            [],
        )
        .unwrap();
    assert_eq!(n, 1);
    drop(conn);
    // Copied into memory, so the forged file can go.
    let c = Codebase::open(&path).unwrap().snapshot().unwrap();
    for ext in ["", "-wal", "-shm", "-journal"] {
        let _ = std::fs::remove_file(format!("{}{ext}", path.display()));
    }
    c
}

fn status(rs: &[alang_check::CheckResult], name: &str) -> Status {
    rs.iter()
        .find(|r| r.property == name)
        .unwrap_or_else(|| panic!("no {name}: {rs:?}"))
        .status
}

#[test]
fn the_round_trip_law_of_a_type_holding_a_function_checks_and_passes() {
    let mut c = cb(TYPES);
    let r = check(&mut c, &Scope::All, &CheckConfig::default()).unwrap();
    assert_eq!(status(&r, "h.fine"), Status::Passed);
    assert_eq!(status(&r, "h.Bag/round-trip"), Status::Passed);
    assert_eq!(status(&r, "h.Fn/round-trip"), Status::Passed);
    assert_eq!(c.via_laws().unwrap().len(), 2);
}

#[test]
fn a_round_trip_law_that_does_not_check_fails_alone() {
    let mut c = broken();
    let cfg = CheckConfig::default();
    let r = check(&mut c, &Scope::All, &cfg).unwrap();
    assert_eq!(status(&r, "h.fine"), Status::Passed);
    assert_eq!(status(&r, "h.Bag/round-trip"), Status::Passed);
    let bad = r.iter().find(|r| r.property == "h.Fn/round-trip").unwrap();
    assert_eq!(bad.status, Status::Failed);
    let fault = bad.fault.as_deref().unwrap();
    assert!(
        fault.starts_with("resolve.unknown_var: unknown variable `h.fn-n`")
            && fault.contains("round-trip law"),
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
    assert_eq!(e.code, "resolve.unknown_var", "{e:?}");
    assert!(e.message.contains("`h.fn-n`"), "{e:?}");
}

#[test]
fn a_snapshot_check_merges_its_laws_and_a_broken_one_does_not_fail_the_merge() {
    let mut c = broken();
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
    let mut c2 = broken();
    let mut lone = delta.clone();
    lone.checks.clear();
    lone.counterexamples.clear();
    lone.proofs.clear();
    absorb(&mut c2, &lone).unwrap();
    assert!(c2.cache_rows().unwrap().laws.is_empty());
}
