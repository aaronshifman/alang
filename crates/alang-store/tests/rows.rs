//! C5b: snapshots of an image, its check-cache rows, and merging a snapshot's new rows back.

use std::panic::{AssertUnwindSafe, catch_unwind};

use alang_store::{AdequacyRow, CacheDelta, CheckRecord, Codebase, Hash, MemberRef, Written};

fn m(b: u8) -> MemberRef {
    MemberRef {
        hash: Hash([b; 32]),
        idx: 0,
    }
}

fn rec(prop: MemberRef, status: &str, evidence: &str, trials: u32) -> CheckRecord {
    CheckRecord {
        prop,
        implementation: None,
        status: status.into(),
        trials,
        seed: 0,
        counterexample: None,
        fault: None,
        discarded: None,
        evidence: evidence.into(),
        bound: None,
        complete: false,
    }
}

fn ade(trials: u32, result: &str) -> AdequacyRow {
    AdequacyRow {
        spec_key: Hash([9; 32]),
        subject: m(8),
        config: "cfg".into(),
        trials,
        result: result.into(),
    }
}

fn temp(tag: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("alang-store-rows-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn a_snapshot_is_an_independent_copy() {
    let dir = temp("copy");
    let mut cb = Codebase::open(dir.join("c.db")).unwrap();
    cb.define("(def a 1)").unwrap();
    let mut snap = cb.snapshot().unwrap();
    assert!(
        snap.view("a").is_ok(),
        "the copy has the image's definitions"
    );
    snap.define("(def only-in-copy 2)").unwrap();
    cb.define("(def only-in-image 3)").unwrap();
    assert!(cb.view("only-in-copy").is_err());
    assert!(snap.view("only-in-image").is_err());
    snap.record_check(&rec(m(1), "passed", "sampled", 100))
        .unwrap();
    assert_eq!(cb.check_record(m(1), None).unwrap(), None);
    drop(cb);
    // The file was never written by the copy.
    let cb = Codebase::open(dir.join("c.db")).unwrap();
    assert!(cb.view("only-in-copy").is_err());
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn the_delta_is_what_changed_on_the_copy() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.record_check(&rec(m(1), "passed", "sampled", 100))
        .unwrap();
    cb.record_check(&rec(m(2), "passed", "sampled", 100))
        .unwrap();
    cb.remember_counterexample(m(1), "[1]").unwrap();
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    assert_eq!(before.checks.len(), 2);
    assert_eq!(before.counterexamples, vec![(m(1), "[1]".to_string())]);
    // Unchanged m(2); replaced m(1); new m(3); a new counterexample; a new adequacy row.
    snap.record_check(&rec(m(1), "passed", "exhaustive", 7))
        .unwrap();
    snap.record_check(&rec(m(3), "failed", "sampled", 4))
        .unwrap();
    snap.remember_counterexample(m(1), "[1]").unwrap();
    snap.remember_counterexample(m(1), "[2]").unwrap();
    snap.record_adequacy(Hash([9; 32]), m(8), "cfg", 50, "{}")
        .unwrap();
    // Work inside a scratch is rolled back, so it is not in the delta.
    snap.scratch(|c| c.record_check(&rec(m(4), "passed", "sampled", 1)).unwrap())
        .unwrap();
    let delta = snap.cache_rows().unwrap().since(&before);
    let mut checks = delta.checks.clone();
    checks.sort_by_key(|w| w.after.prop);
    assert_eq!(
        checks,
        vec![
            Written {
                before: Some(rec(m(1), "passed", "sampled", 100)),
                after: rec(m(1), "passed", "exhaustive", 7),
            },
            Written {
                before: None,
                after: rec(m(3), "failed", "sampled", 4)
            },
        ]
    );
    assert_eq!(delta.counterexamples, vec![(m(1), "[2]".to_string())]);
    assert_eq!(
        delta.adequacy,
        vec![Written {
            before: None,
            after: ade(50, "{}")
        }]
    );
    assert!(!delta.is_empty());
    assert!(before.since(&before).is_empty());
}

/// Merges `delta` with a `prefer_incoming` that records its calls and answers `answer`.
fn merge(cb: &mut Codebase, delta: &CacheDelta, answer: bool) -> Vec<(CheckRecord, CheckRecord)> {
    let mut asked = Vec::new();
    cb.merge_cache(delta, |cur, inc| {
        asked.push((cur.clone(), inc.clone()));
        answer
    })
    .unwrap();
    asked
}

#[test]
fn an_unchanged_or_missing_row_takes_the_incoming_one() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let pass = rec(m(1), "passed", "exhaustive", 9);
    let fail = rec(m(1), "failed", "sampled", 3);
    cb.record_check(&pass).unwrap();
    let delta = CacheDelta {
        checks: vec![
            // The image still has what the copy started from: the copy's verdict replaces it,
            // as an inline check would have (here a failure replacing a pass).
            Written {
                before: Some(pass.clone()),
                after: fail.clone(),
            },
            // New on both sides' terms.
            Written {
                before: None,
                after: rec(m(2), "passed", "sampled", 100),
            },
        ],
        counterexamples: vec![],
        adequacy: vec![],
        ..CacheDelta::default()
    };
    assert!(
        merge(&mut cb, &delta, false).is_empty(),
        "no concurrent row: nothing to decide"
    );
    assert_eq!(cb.check_record(m(1), None).unwrap(), Some(fail));
    assert_eq!(
        cb.check_record(m(2), None).unwrap(),
        Some(rec(m(2), "passed", "sampled", 100))
    );
}

#[test]
fn a_concurrent_row_is_decided_by_the_caller() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let theirs = rec(m(1), "passed", "sampled", 100);
    let ours = rec(m(1), "passed", "exhaustive", 9);
    cb.record_check(&theirs).unwrap();
    let delta = CacheDelta {
        checks: vec![Written {
            before: None,
            after: ours.clone(),
        }],
        ..CacheDelta::default()
    };
    // Kept.
    assert_eq!(
        merge(&mut cb, &delta, false),
        vec![(theirs.clone(), ours.clone())]
    );
    assert_eq!(cb.check_record(m(1), None).unwrap(), Some(theirs));
    // Replaced.
    merge(&mut cb, &delta, true);
    assert_eq!(cb.check_record(m(1), None).unwrap(), Some(ours.clone()));
    // Already equal: not asked.
    assert!(merge(&mut cb, &delta, false).is_empty());
}

#[test]
fn counterexamples_are_a_union_and_adequacy_keeps_more_trials() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.remember_counterexample(m(1), "[0]").unwrap();
    cb.record_adequacy(Hash([9; 32]), m(8), "cfg", 200, "{\"theirs\":1}")
        .unwrap();
    let delta = CacheDelta {
        checks: vec![],
        counterexamples: vec![
            (m(1), "[0]".into()),
            (m(1), "[5]".into()),
            (m(1), "[3]".into()),
        ],
        // A concurrent adequacy row with more trials stays.
        adequacy: vec![Written {
            before: None,
            after: ade(50, "{}"),
        }],
        ..CacheDelta::default()
    };
    merge(&mut cb, &delta, true);
    assert_eq!(cb.counterexamples(m(1)).unwrap(), vec!["[0]", "[5]", "[3]"]);
    assert_eq!(
        cb.adequacy_record(Hash([9; 32]), m(8), "cfg").unwrap(),
        Some((200, "{\"theirs\":1}".to_string()))
    );
    // With at least as many trials, the incoming row wins.
    let delta = CacheDelta {
        adequacy: vec![Written {
            before: None,
            after: ade(200, "{\"ours\":1}"),
        }],
        ..CacheDelta::default()
    };
    merge(&mut cb, &delta, true);
    assert_eq!(
        cb.adequacy_record(Hash([9; 32]), m(8), "cfg").unwrap(),
        Some((200, "{\"ours\":1}".to_string()))
    );
}

#[test]
fn a_merge_is_all_or_nothing() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.record_check(&rec(m(2), "passed", "sampled", 1)).unwrap();
    let delta = CacheDelta {
        checks: vec![
            Written {
                before: None,
                after: rec(m(1), "passed", "sampled", 100),
            },
            Written {
                before: None,
                after: rec(m(2), "passed", "sampled", 100),
            },
        ],
        counterexamples: vec![(m(1), "[1]".into())],
        adequacy: vec![],
        ..CacheDelta::default()
    };
    let r = catch_unwind(AssertUnwindSafe(|| {
        cb.merge_cache(&delta, |_, _| panic!("prefer panics"))
            .unwrap()
    }));
    assert!(r.is_err());
    assert_eq!(
        cb.check_record(m(1), None).unwrap(),
        None,
        "the first row was undone"
    );
    assert!(cb.counterexamples(m(1)).unwrap().is_empty());
    // The connection is usable afterwards (not left inside a transaction).
    cb.define("(def after-panic 1)").unwrap();
    assert!(cb.view("after-panic").is_ok());
}

#[test]
fn an_unchanged_adequacy_row_takes_the_incoming_one_even_with_fewer_trials() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.record_adequacy(Hash([9; 32]), m(8), "cfg", 200, "{\"old\":1}")
        .unwrap();
    // The image still has what the copy started from: the copy's result replaces it, as an
    // inline run would have.
    let delta = CacheDelta {
        adequacy: vec![Written {
            before: Some(ade(200, "{\"old\":1}")),
            after: ade(50, "{\"new\":1}"),
        }],
        ..CacheDelta::default()
    };
    merge(&mut cb, &delta, false);
    assert_eq!(
        cb.adequacy_record(Hash([9; 32]), m(8), "cfg").unwrap(),
        Some((50, "{\"new\":1}".to_string()))
    );
}
