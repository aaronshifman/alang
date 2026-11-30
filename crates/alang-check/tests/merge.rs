//! C5b: merging a pooled check's rows back keeps the stronger evidence.

use std::time::Duration;

use alang_check::adequacy::{AdequacyConfig, adequacy};
use alang_check::{CheckConfig, Evidence, Scope, absorb, cached, check, prefer_incoming};
use alang_store::{CacheDelta, CheckRecord, Codebase, Hash, Kind, MemberRef, Written};

fn m(b: u8) -> MemberRef {
    MemberRef {
        hash: Hash([b; 32]),
        idx: 0,
    }
}

fn pass(e: Evidence, trials: u32) -> CheckRecord {
    CheckRecord {
        prop: m(1),
        implementation: None,
        status: "passed".into(),
        trials,
        seed: 0,
        counterexample: None,
        fault: None,
        discarded: None,
        evidence: e.as_str().into(),
        bound: e.bound(),
        complete: e.complete(),
        generator: alang_check::GENERATOR_VERSION,
    }
}

fn fail() -> CheckRecord {
    CheckRecord {
        status: "failed".into(),
        counterexample: Some("[\"3\"]".into()),
        ..pass(Evidence::Sampled, 4)
    }
}

const EX4: Evidence = Evidence::Exhaustive {
    bound: 4,
    complete: false,
};
const EX9: Evidence = Evidence::Exhaustive {
    bound: 9,
    complete: false,
};
const EX2C: Evidence = Evidence::Exhaustive {
    bound: 2,
    complete: true,
};

#[test]
fn the_stronger_pass_wins_whichever_side_it_is_on() {
    let ladder = [
        pass(Evidence::Example, 1),
        pass(Evidence::Sampled, 50),
        pass(Evidence::Sampled, 100),
        pass(EX4, 30),
        pass(EX9, 30),
        pass(EX2C, 10),
        pass(Evidence::Proved, 0),
    ];
    for (i, weak) in ladder.iter().enumerate() {
        for strong in &ladder[i + 1..] {
            assert!(
                prefer_incoming(weak, strong),
                "{strong:?} replaces {weak:?}"
            );
            assert!(
                !prefer_incoming(strong, weak),
                "{weak:?} doesn't replace {strong:?}"
            );
        }
        // A tie goes to the newer row.
        assert!(prefer_incoming(weak, weak));
    }
}

/// A sampled pass by an older generator loses to any current pass, even a weaker one, and a
/// current sampled pass replaces it whichever has more trials (N5a A2).
#[test]
fn a_current_pass_beats_a_stale_sampled_pass() {
    let stale = CheckRecord {
        generator: 0,
        ..pass(Evidence::Sampled, 1000)
    };
    for fresh in [
        pass(Evidence::Example, 1),
        pass(Evidence::Sampled, 50),
        pass(EX4, 30),
        pass(Evidence::Proved, 0),
    ] {
        assert!(prefer_incoming(&stale, &fresh), "{fresh:?} replaces it");
        assert!(!prefer_incoming(&fresh, &stale), "{fresh:?} is kept");
    }
}

fn status(s: &str) -> CheckRecord {
    CheckRecord {
        status: s.into(),
        fault: Some("eval.budget_exceeded: out of steps".into()),
        ..pass(Evidence::Sampled, 4)
    }
}

#[test]
fn a_counterexample_beats_a_pass_and_anything_else_goes_to_the_newer_row() {
    let passes = [
        pass(Evidence::Example, 1),
        pass(EX9, 30),
        pass(Evidence::Proved, 0),
    ];
    let failed_without = CheckRecord {
        counterexample: None,
        ..fail()
    };
    for p in &passes {
        // A failure with a counterexample stays, whichever side it is on.
        assert!(prefer_incoming(p, &fail()), "{p:?}");
        assert!(!prefer_incoming(&fail(), p), "{p:?}");
        // Without one, the newer row wins.
        assert!(prefer_incoming(p, &status("budget_exceeded")));
        assert!(prefer_incoming(&status("budget_exceeded"), p));
        assert!(prefer_incoming(p, &failed_without));
        assert!(prefer_incoming(&failed_without, p));
    }
    // Two non-passes: the newer row.
    assert!(prefer_incoming(&fail(), &status("budget_exceeded")));
    assert!(prefer_incoming(&status("budget_exceeded"), &fail()));
}

/// Absorbs one incoming row over `current`, returning the row kept and the notes.
fn meet(current: &CheckRecord, incoming: &CheckRecord) -> (CheckRecord, usize) {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.record_check(current).unwrap();
    let delta = CacheDelta {
        checks: vec![Written {
            before: None,
            after: incoming.clone(),
        }],
        ..CacheDelta::default()
    };
    let notes = absorb(&mut cb, &delta).unwrap();
    assert!(notes.iter().all(|n| n.code == "internal"), "{notes:?}");
    (cb.check_record(m(1), None).unwrap().unwrap(), notes.len())
}

#[test]
fn a_counterexample_contradicting_a_pass_is_kept_with_a_note() {
    // Incoming failure over a pass, and a pass over a cached failure: the failure stays.
    assert_eq!(meet(&pass(EX9, 30), &fail()), (fail(), 1));
    assert_eq!(meet(&fail(), &pass(EX9, 30)), (fail(), 1));
    // A budget verdict meeting a pass: the newer row, no note.
    assert_eq!(
        meet(&pass(EX9, 30), &status("budget_exceeded")),
        (status("budget_exceeded"), 0)
    );
    assert_eq!(
        meet(&status("budget_exceeded"), &pass(EX9, 30)),
        (pass(EX9, 30), 0)
    );
    // Agreeing passes: the stronger, no note.
    assert_eq!(
        meet(&pass(EX4, 30), &pass(Evidence::Sampled, 100)),
        (pass(EX4, 30), 0)
    );
}

fn law_member(cb: &Codebase, name: &str) -> MemberRef {
    cb.props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == name)
        .unwrap()
        .member
}

/// A per-trial timeout generous enough that a loaded machine cannot turn a verdict into a
/// timeout (as in `tests/exhaustive.rs`).
fn cfg(exhaustive: bool) -> CheckConfig {
    let d = CheckConfig::default();
    CheckConfig {
        time: Duration::from_secs(30),
        exhaustive,
        trial: alang_interp::Config {
            timeout: Duration::from_secs(30),
            ..d.trial
        },
        ..d
    }
}

/// A check on a snapshot, merged back: the image ends up as if it had run there, with the
/// stronger evidence kept when the image was checked meanwhile.
#[test]
fn a_snapshot_check_merges_back_with_the_stronger_evidence() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(law small-bool (fn (b) (if b true (not b))))")
        .unwrap();
    let law = law_member(&cb, "small-bool");
    // On the snapshot: an exhaustive check (Bool has 2 inputs: complete).
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    let rs = check(&mut snap, &Scope::Named("small-bool".into()), &cfg(true)).unwrap();
    assert!(rs[0].evidence.is_some_and(|e| e.complete()), "{rs:?}");
    let delta = snap.cache_rows().unwrap().since(&before);
    assert_eq!(delta.checks.len(), 1);
    // Meanwhile on the image: a sampled check of the same law.
    check(&mut cb, &Scope::Named("small-bool".into()), &cfg(false)).unwrap();
    assert_eq!(
        cb.check_record(law, None).unwrap().unwrap().evidence,
        "sampled",
        "the image's own check"
    );
    assert!(absorb(&mut cb, &delta).unwrap().is_empty());
    let shown = cached(&cb, "small-bool").unwrap();
    assert!(shown[0].evidence.is_some_and(|e| e.complete()), "{shown:?}");
}

#[test]
fn rows_of_members_no_longer_current_are_kept() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(law always (fn (n) (eq (+ n 0) n)))").unwrap();
    let old = law_member(&cb, "always");
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    check(&mut snap, &Scope::Named("always".into()), &cfg(false)).unwrap();
    let delta = snap.cache_rows().unwrap().since(&before);
    // The law moves on the image before the merge.
    cb.update("always", "(law always (fn (n) (eq (* n 1) n)))")
        .unwrap();
    assert_ne!(law_member(&cb, "always"), old);
    absorb(&mut cb, &delta).unwrap();
    assert_eq!(
        cb.check_record(old, None).unwrap().unwrap().status,
        "passed"
    );
}

/// The smallest adequacy setup of `tests/adequacy.rs`: `sort` under a spec its definition passes.
const SORT: &str = "(data (List a) (Nil) (Cons a (List a)))
(def insert (fn (x xs) (match xs ((Nil) (Cons x (Nil))) ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (insert x r)))))))
(def sort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (insert x (sort r))))))
(def sorted? (fn (xs) (match xs ((Nil) true) ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (<= x y) (sorted? r) false)))))))
(spec sort : (-> (List Int) (List Int)) (prop sorted (fn (xs) (sorted? (sort xs)))))";

#[test]
fn adequacy_on_a_snapshot_merges_only_its_result() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(SORT).unwrap();
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    let acfg = AdequacyConfig::default();
    let a = adequacy(&mut snap, "sort", None, &acfg).unwrap();
    assert!(a.run > 0 && a.unrun == 0, "{a:#?}");
    let delta = snap.cache_rows().unwrap().since(&before);
    assert_eq!(delta.adequacy.len(), 1, "the result is cached");
    // The mutants' checks ran inside a rolled-back scratch: none of them travel back. Only
    // the baseline's rows (the spec's own properties against the real definition) may.
    let subject = cb.current_member(Kind::Term, "sort").unwrap().unwrap();
    assert!(
        delta
            .checks
            .iter()
            .all(|w| w.after.implementation == Some(subject)),
        "{delta:#?}"
    );
    absorb(&mut cb, &delta).unwrap();
    let rows = cb.cache_rows().unwrap().adequacy;
    assert_eq!(rows, snap.cache_rows().unwrap().adequacy);
    // The image reuses it: a second run on the image is served from the merged row. To tell a
    // cache hit from a re-run, the row now holds a sentinel no real run produces.
    let row = &rows[0];
    let sentinel = alang_check::adequacy::Adequacy {
        killed: 999,
        ..a.clone()
    };
    cb.record_adequacy(
        row.spec_key,
        row.subject,
        &row.config,
        row.trials,
        &serde_json::to_string(&sentinel).unwrap(),
    )
    .unwrap();
    let again = adequacy(&mut cb, "sort", None, &acfg).unwrap();
    assert_eq!(again.killed, 999, "{again:#?}");
}
