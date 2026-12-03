//! C5b: snapshots of an image, its check-cache rows, and merging a snapshot's new rows back.

use std::panic::{AssertUnwindSafe, catch_unwind};

use alang_store::{
    AdequacyRow, CacheDelta, CheckRecord, Codebase, Hash, MemberRef, ModularRecord,
    PreconditionRecord, Written,
};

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
        generator: 0,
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

fn temp(tag: &str) -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix(&format!("alang-store-rows-{tag}-"))
        .tempdir()
        .unwrap()
}

#[test]
fn a_snapshot_is_an_independent_copy() {
    let dir = temp("copy");
    let mut cb = Codebase::open(dir.path().join("c.db")).unwrap();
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
    let cb = Codebase::open(dir.path().join("c.db")).unwrap();
    assert!(cb.view("only-in-copy").is_err());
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

/// A modular proof row (V6 A9) for the key `Hash([k; 32])`, by `solver`.
fn modular(k: u8, solver: &str) -> ModularRecord {
    ModularRecord {
        key: Hash([k; 32]),
        prop_name: format!("p{k}"),
        method: "smt".into(),
        solver: solver.into(),
        encoding: 1,
        assumptions: "[]".into(),
        callees: "[\"append\"]".into(),
        // Opaque to the store: not the format alang-check writes.
        axioms: format!("[[\"{k}\"]]"),
    }
}

#[test]
fn recorded_replaced_and_forgotten_modular_proofs_are_in_the_delta() {
    let mut cb = Codebase::open_in_memory().unwrap();
    for k in 1..=3 {
        cb.record_modular_proof(&modular(k, "z3 1")).unwrap();
    }
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    assert_eq!(before.modular_proofs.len(), 3);
    // 1 unchanged; 2 replaced; 3 forgotten; 4 new.
    snap.record_modular_proof(&modular(2, "z3 2")).unwrap();
    snap.forget_modular_proof(Hash([3; 32])).unwrap();
    snap.record_modular_proof(&modular(4, "z3 2")).unwrap();
    let delta = snap.cache_rows().unwrap().since(&before);
    let mut written = delta.modular_proofs.clone();
    written.sort_by_key(|w| w.after.key);
    assert_eq!(
        written,
        vec![
            Written {
                before: Some(modular(2, "z3 1")),
                after: modular(2, "z3 2"),
            },
            Written {
                before: None,
                after: modular(4, "z3 2"),
            },
        ]
    );
    assert_eq!(delta.forgotten_modular, vec![modular(3, "z3 1")]);
    assert!(delta.proofs.is_empty() && delta.checks.is_empty());
    assert!(!delta.is_empty());
    // Merged into an image that did not change meanwhile, it is what the snapshot holds.
    merge(&mut cb, &delta, false);
    assert_eq!(cb.cache_rows().unwrap().modular_proofs.len(), 3);
    assert_eq!(
        cb.modular_proof(Hash([2; 32])).unwrap(),
        Some(modular(2, "z3 2"))
    );
    assert_eq!(cb.modular_proof(Hash([3; 32])).unwrap(), None);
    assert_eq!(
        cb.modular_proof(Hash([4; 32])).unwrap(),
        Some(modular(4, "z3 2"))
    );
}

/// V5.1 item 4: a row's axioms read back as written, and a property's rows come newest first.
#[test]
fn modular_proofs_keep_their_axioms_and_list_by_name() {
    let mut cb = Codebase::open_in_memory().unwrap();
    for k in 1..=3 {
        cb.record_modular_proof(&modular(k, "z3 1")).unwrap();
    }
    let other = ModularRecord {
        prop_name: "p1".into(),
        axioms: String::new(),
        ..modular(4, "z3 1")
    };
    cb.record_modular_proof(&other).unwrap();
    assert_eq!(
        cb.modular_proof(Hash([2; 32])).unwrap(),
        Some(modular(2, "z3 1"))
    );
    assert_eq!(
        cb.modular_proofs_for("p1", 8).unwrap(),
        vec![other.clone(), modular(1, "z3 1")]
    );
    assert_eq!(cb.modular_proofs_for("p1", 1).unwrap(), vec![other]);
    assert_eq!(cb.modular_proofs_for("p9", 8).unwrap(), vec![]);
}

#[test]
fn a_modular_forget_alone_is_not_an_empty_delta() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.record_modular_proof(&modular(1, "z3 1")).unwrap();
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    snap.forget_modular_proof(Hash([1; 32])).unwrap();
    let delta = snap.cache_rows().unwrap().since(&before);
    assert!(!delta.is_empty());
    merge(&mut cb, &delta, false);
    assert_eq!(cb.modular_proof(Hash([1; 32])).unwrap(), None);
    assert!(!cb.has_modular_proofs().unwrap());
}

#[test]
fn a_modular_proof_changed_meanwhile_keeps_the_images_row() {
    let mut cb = Codebase::open_in_memory().unwrap();
    // Another check proved 1 meanwhile: our new proof of it does not replace theirs.
    cb.record_modular_proof(&modular(1, "theirs")).unwrap();
    // Another check forgot 2 meanwhile: our replacement does not bring it back.
    // Another check replaced 3 meanwhile: our forget does not drop theirs.
    cb.record_modular_proof(&modular(3, "theirs")).unwrap();
    let delta = CacheDelta {
        modular_proofs: vec![
            Written {
                before: None,
                after: modular(1, "ours"),
            },
            Written {
                before: Some(modular(2, "old")),
                after: modular(2, "ours"),
            },
        ],
        forgotten_modular: vec![modular(3, "old"), modular(5, "old")],
        ..CacheDelta::default()
    };
    merge(&mut cb, &delta, false);
    assert_eq!(
        cb.modular_proof(Hash([1; 32])).unwrap(),
        Some(modular(1, "theirs"))
    );
    assert_eq!(cb.modular_proof(Hash([2; 32])).unwrap(), None);
    assert_eq!(
        cb.modular_proof(Hash([3; 32])).unwrap(),
        Some(modular(3, "theirs"))
    );
    assert_eq!(cb.modular_proof(Hash([5; 32])).unwrap(), None);
}

#[test]
fn a_modular_replacement_does_not_revive_a_row_the_image_forgot_meanwhile() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.record_modular_proof(&modular(1, "p")).unwrap();
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    // The snapshot replaces the row while another check forgets it in the image.
    snap.record_modular_proof(&modular(1, "p2")).unwrap();
    cb.forget_modular_proof(Hash([1; 32])).unwrap();
    let delta = snap.cache_rows().unwrap().since(&before);
    assert_eq!(delta.modular_proofs.len(), 1);
    merge(&mut cb, &delta, false);
    assert_eq!(cb.modular_proof(Hash([1; 32])).unwrap(), None);
}

/// A precondition-check row (V6 A12) of caller `Hash([c; 32])` under the key `Hash([k; 32])`.
fn precondition(c: u8, k: u8, warnings: &str) -> PreconditionRecord {
    PreconditionRecord {
        caller: m(c),
        key: Hash([k; 32]),
        solver: "z3 1".into(),
        encoding: 1,
        warnings: warnings.into(),
    }
}

#[test]
fn precondition_checks_round_trip_and_are_in_the_delta() {
    let mut cb = Codebase::open_in_memory().unwrap();
    assert_eq!(cb.precondition_check(m(1), Hash([1; 32])).unwrap(), None);
    cb.record_precondition_check(&precondition(1, 1, "[]"))
        .unwrap();
    cb.record_precondition_check(&precondition(2, 1, "[]"))
        .unwrap();
    assert_eq!(
        cb.precondition_check(m(1), Hash([1; 32])).unwrap(),
        Some(precondition(1, 1, "[]"))
    );
    // Keyed by caller and key: another key of the same caller is another row.
    assert_eq!(cb.precondition_check(m(1), Hash([2; 32])).unwrap(), None);
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    assert_eq!(before.preconditions.len(), 2);
    // 1 replaced; 2 unchanged; 3 new.
    snap.record_precondition_check(&precondition(1, 1, "[\"w\"]"))
        .unwrap();
    snap.record_precondition_check(&precondition(3, 1, "[]"))
        .unwrap();
    let delta = snap.cache_rows().unwrap().since(&before);
    let mut written = delta.preconditions.clone();
    written.sort_by_key(|w| w.after.caller.hash);
    assert_eq!(
        written,
        vec![
            Written {
                before: Some(precondition(1, 1, "[]")),
                after: precondition(1, 1, "[\"w\"]"),
            },
            Written {
                before: None,
                after: precondition(3, 1, "[]"),
            },
        ]
    );
    assert!(!delta.is_empty());
    assert!(delta.checks.is_empty() && delta.proofs.is_empty());
    merge(&mut cb, &delta, false);
    assert_eq!(cb.cache_rows().unwrap().preconditions.len(), 3);
    assert_eq!(
        cb.precondition_check(m(1), Hash([1; 32])).unwrap(),
        Some(precondition(1, 1, "[\"w\"]"))
    );
}

#[test]
fn a_precondition_check_changed_meanwhile_keeps_the_images_row() {
    let mut cb = Codebase::open_in_memory().unwrap();
    // Another check wrote 1 meanwhile: ours, written over nothing, does not replace it.
    cb.record_precondition_check(&precondition(1, 1, "[\"theirs\"]"))
        .unwrap();
    // Another check replaced 2 meanwhile: ours, written over the old row, does not either.
    cb.record_precondition_check(&precondition(2, 1, "[\"theirs\"]"))
        .unwrap();
    let delta = CacheDelta {
        preconditions: vec![
            Written {
                before: None,
                after: precondition(1, 1, "[\"ours\"]"),
            },
            Written {
                before: Some(precondition(2, 1, "[\"old\"]")),
                after: precondition(2, 1, "[\"ours\"]"),
            },
            // A row the image never had: written.
            Written {
                before: None,
                after: precondition(3, 1, "[\"ours\"]"),
            },
        ],
        ..CacheDelta::default()
    };
    merge(&mut cb, &delta, false);
    let warnings = |c: u8| {
        cb.precondition_check(m(c), Hash([1; 32]))
            .unwrap()
            .map(|r| r.warnings)
    };
    assert_eq!(warnings(1).as_deref(), Some("[\"theirs\"]"));
    assert_eq!(warnings(2).as_deref(), Some("[\"theirs\"]"));
    assert_eq!(warnings(3).as_deref(), Some("[\"ours\"]"));
}

#[test]
fn precondition_checks_are_not_exported() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(law refl (fn (x) (eq x x)))").unwrap();
    c.record_precondition_check(&precondition(1, 1, "[]"))
        .unwrap();
    let srcs = c.sources().unwrap();
    let mut d = Codebase::open_in_memory().unwrap();
    d.import_batches(&srcs.iter().map(|s| s.source.as_str()).collect::<Vec<_>>())
        .unwrap();
    assert!(d.cache_rows().unwrap().preconditions.is_empty());
}

/// A snapshot that stored a round-trip law (A8) and recorded a check of it: the delta carries
/// the law.
fn law_delta() -> (Codebase, CacheDelta) {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(data (L a) (N) (C a (L a)))
(def bag-of (fn (xs) (Bag xs)))
(def bag-items (fn (b) (match b ((Bag xs) xs))))
(data (Bag a) (opaque) (generate-via bag-of) (canonical-via bag-items) (Bag (L a)))",
    )
    .unwrap();
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    let laws = snap.via_laws().unwrap();
    assert_eq!(laws.len(), 1, "{laws:?}");
    snap.record_check(&rec(laws[0].member, "passed", "sampled", 1))
        .unwrap();
    let delta = snap.cache_rows().unwrap().since(&before);
    assert_eq!(delta.laws.len(), 1, "{delta:?}");
    (cb, delta)
}

#[test]
fn a_merged_law_must_be_the_group_its_member_names() {
    let refused = |forge: &dyn Fn(&mut alang_store::UnnamedLaw)| {
        let (mut cb, mut delta) = law_delta();
        forge(&mut delta.laws[0]);
        // The row is about the forged member, so the law is stored with it.
        delta.checks[0].after.prop = delta.laws[0].member;
        let e = cb.merge_cache(&delta, |_, _| true).unwrap_err();
        assert_eq!(e.code, "internal", "{e:?}");
        // Nothing was merged.
        assert!(cb.cache_rows().unwrap().laws.is_empty());
        assert!(cb.cache_rows().unwrap().checks.is_empty());
    };
    // Bytes that are not the member's group.
    refused(&|l| l.bytes.push(0));
    // A member index past the group's one member.
    refused(&|l| l.member.idx = 1);
    // Bytes that hash to the member but are not a law's group.
    refused(&|l| {
        l.bytes = b"not a law".to_vec();
        l.member.hash = Hash::of(&l.bytes);
    });
    // The real one merges.
    let (mut cb, delta) = law_delta();
    cb.merge_cache(&delta, |_, _| true).unwrap();
    assert_eq!(cb.cache_rows().unwrap().laws, delta.laws);
}

/// An adequacy row's `spec_key`: its properties' members, sorted, each as hash then
/// little-endian index, hashed. Cached rows are keyed by it, so its bytes never change.
#[test]
fn spec_key_hashes_the_sorted_members() {
    let a = MemberRef {
        hash: Hash([3; 32]),
        idx: 7,
    };
    let b = MemberRef {
        hash: Hash([1; 32]),
        idx: 258,
    };
    let mut bytes = Vec::new();
    for r in [b, a] {
        bytes.extend_from_slice(&r.hash.0);
        bytes.extend_from_slice(&r.idx.to_le_bytes());
    }
    assert_eq!(alang_store::spec_key(&[a, b]), Hash::of(&bytes));
    assert_eq!(alang_store::spec_key(&[b, a]), Hash::of(&bytes));
    let mut one = a.hash.0.to_vec();
    one.extend_from_slice(&a.idx.to_le_bytes());
    assert_eq!(alang_store::spec_key(&[a]), Hash::of(&one));
}
