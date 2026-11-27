//! V5 on C5b: proofs a check records or forgets on a snapshot reach the image's delta, and
//! merge unless the image's row for the key changed meanwhile.

use alang_store::{CacheDelta, Codebase, Hash, MemberRef, ProofRecord, Written};

fn m(b: u8) -> MemberRef {
    MemberRef {
        hash: Hash([b; 32]),
        idx: 0,
    }
}

fn proof(prop: MemberRef, solver: &str) -> ProofRecord {
    ProofRecord {
        prop,
        implementation: None,
        method: "smt".into(),
        solver: solver.into(),
        encoding: 1,
        assumptions: "[]".into(),
    }
}

fn merge(cb: &mut Codebase, delta: &CacheDelta) {
    cb.merge_cache(delta, |_, _| panic!("no checks rows to decide"))
        .unwrap();
}

#[test]
fn recorded_replaced_and_forgotten_proofs_are_in_the_delta() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.record_proof(&proof(m(1), "z3 1")).unwrap();
    cb.record_proof(&proof(m(2), "z3 1")).unwrap();
    cb.record_proof(&proof(m(3), "z3 1")).unwrap();
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    assert_eq!(before.proofs.len(), 3);
    // m(1) unchanged; m(2) replaced; m(3) forgotten; m(4) new.
    snap.record_proof(&proof(m(2), "z3 2")).unwrap();
    snap.forget_proof(m(3), None).unwrap();
    snap.record_proof(&proof(m(4), "z3 2")).unwrap();
    let delta = snap.cache_rows().unwrap().since(&before);
    let mut proofs = delta.proofs.clone();
    proofs.sort_by_key(|w| w.after.prop);
    assert_eq!(
        proofs,
        vec![
            Written {
                before: Some(proof(m(2), "z3 1")),
                after: proof(m(2), "z3 2"),
            },
            Written {
                before: None,
                after: proof(m(4), "z3 2"),
            },
        ]
    );
    assert_eq!(delta.forgotten_proofs, vec![proof(m(3), "z3 1")]);
    assert!(delta.checks.is_empty());
    assert!(!delta.is_empty());
    // Merged into an image that did not change meanwhile, it is what the snapshot holds.
    merge(&mut cb, &delta);
    assert_eq!(cb.cache_rows().unwrap().proofs.len(), 3);
    assert_eq!(
        cb.proof_record(m(2), None).unwrap(),
        Some(proof(m(2), "z3 2"))
    );
    assert_eq!(cb.proof_record(m(3), None).unwrap(), None);
    assert_eq!(
        cb.proof_record(m(4), None).unwrap(),
        Some(proof(m(4), "z3 2"))
    );
}

#[test]
fn a_forget_alone_is_not_an_empty_delta() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.record_proof(&proof(m(1), "z3 1")).unwrap();
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    snap.forget_proof(m(1), None).unwrap();
    let delta = snap.cache_rows().unwrap().since(&before);
    assert!(!delta.is_empty());
    merge(&mut cb, &delta);
    assert_eq!(cb.proof_record(m(1), None).unwrap(), None);
}

#[test]
fn a_proof_changed_meanwhile_keeps_the_images_row() {
    let mut cb = Codebase::open_in_memory().unwrap();
    // Another check proved m(1) meanwhile: our new proof of it does not replace theirs.
    cb.record_proof(&proof(m(1), "theirs")).unwrap();
    // Another check forgot m(2) meanwhile: our replacement does not bring it back.
    // Another check replaced m(3) meanwhile: our forget does not drop theirs.
    cb.record_proof(&proof(m(3), "theirs")).unwrap();
    let delta = CacheDelta {
        proofs: vec![
            Written {
                before: None,
                after: proof(m(1), "ours"),
            },
            Written {
                before: Some(proof(m(2), "old")),
                after: proof(m(2), "ours"),
            },
        ],
        forgotten_proofs: vec![proof(m(3), "old"), proof(m(5), "old")],
        ..CacheDelta::default()
    };
    merge(&mut cb, &delta);
    assert_eq!(
        cb.proof_record(m(1), None).unwrap(),
        Some(proof(m(1), "theirs"))
    );
    assert_eq!(cb.proof_record(m(2), None).unwrap(), None);
    assert_eq!(
        cb.proof_record(m(3), None).unwrap(),
        Some(proof(m(3), "theirs"))
    );
    assert_eq!(cb.proof_record(m(5), None).unwrap(), None);
}

#[test]
fn a_proof_row_and_an_implementations_row_are_separate_keys() {
    let mut cb = Codebase::open_in_memory().unwrap();
    let law = proof(m(1), "z3 1");
    let against = ProofRecord {
        implementation: Some(m(9)),
        ..proof(m(1), "z3 1")
    };
    cb.record_proof(&law).unwrap();
    cb.record_proof(&against).unwrap();
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    snap.forget_proof(m(1), Some(m(9))).unwrap();
    let delta = snap.cache_rows().unwrap().since(&before);
    assert_eq!(delta.forgotten_proofs, vec![against]);
    merge(&mut cb, &delta);
    assert_eq!(cb.proof_record(m(1), None).unwrap(), Some(law));
    assert_eq!(cb.proof_record(m(1), Some(m(9))).unwrap(), None);
}

#[test]
fn a_replacement_does_not_revive_a_proof_the_image_forgot_meanwhile() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.record_proof(&proof(m(1), "p")).unwrap();
    let mut snap = cb.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    // The snapshot replaces P with P2 while another check forgets P in the image.
    snap.record_proof(&proof(m(1), "p2")).unwrap();
    cb.forget_proof(m(1), None).unwrap();
    let delta = snap.cache_rows().unwrap().since(&before);
    assert_eq!(
        delta.proofs,
        vec![Written {
            before: Some(proof(m(1), "p")),
            after: proof(m(1), "p2"),
        }]
    );
    merge(&mut cb, &delta);
    assert_eq!(cb.proof_record(m(1), None).unwrap(), None);
}
