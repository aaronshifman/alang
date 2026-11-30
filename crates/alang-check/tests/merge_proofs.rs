//! V5 on C5b: a refutation merged next to a proof of the same property keeps the failure, and
//! the merge forgets the contradicted proof (A16), whichever was merged first.

mod common;

use alang_check::{Status, absorb, cached};
use alang_store::{CacheDelta, CheckRecord, Codebase, Hash, MemberRef, ProofRecord, Written};
use common::modular_row;

const LAW: &str = "(law refl (fn (n) (eq n n)))";

fn law(cb: &Codebase) -> MemberRef {
    cb.props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == "refl")
        .unwrap()
        .member
}

fn pass(prop: MemberRef) -> CheckRecord {
    CheckRecord {
        prop,
        implementation: None,
        status: "passed".into(),
        trials: 100,
        seed: 0,
        counterexample: None,
        fault: None,
        discarded: None,
        evidence: "sampled".into(),
        bound: None,
        complete: false,
        generator: alang_check::GENERATOR_VERSION,
    }
}

fn refuted(prop: MemberRef) -> CheckRecord {
    CheckRecord {
        status: "failed".into(),
        counterexample: Some("[\"3\"]".into()),
        ..pass(prop)
    }
}

fn proof(prop: MemberRef) -> ProofRecord {
    ProofRecord {
        prop,
        implementation: None,
        method: "smt".into(),
        solver: "z3 test".into(),
        encoding: alang_smt::ENCODING_VERSION,
        assumptions: "[]".into(),
    }
}

/// The failure stands and the contradicted proof is gone, so reading shows a plain failure.
fn assert_failure_kept(cb: &Codebase, p: MemberRef) {
    assert_eq!(cb.check_record(p, None).unwrap(), Some(refuted(p)));
    assert_eq!(cb.proof_record(p, None).unwrap(), None);
    let rs = cached(cb, "refl").unwrap();
    assert_eq!(rs[0].status, Status::Failed, "{rs:#?}");
    assert!(rs[0].proof.is_none(), "{rs:#?}");
    assert!(rs[0].warnings.is_empty(), "{rs:#?}");
}

#[test]
fn a_refutation_beats_a_concurrently_merged_proof() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(LAW).unwrap();
    let p = law(&cb);
    // Merged meanwhile by a check that proved it.
    cb.record_check(&pass(p)).unwrap();
    cb.record_proof(&proof(p)).unwrap();
    let delta = CacheDelta {
        checks: vec![Written {
            before: None,
            after: refuted(p),
        }],
        counterexamples: vec![(p, "[3]".into())],
        ..CacheDelta::default()
    };
    let notes = absorb(&mut cb, &delta).unwrap();
    assert_eq!(notes.len(), 1, "{notes:?}");
    assert_failure_kept(&cb, p);
}

#[test]
fn a_proof_does_not_displace_a_concurrently_merged_refutation() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(LAW).unwrap();
    let p = law(&cb);
    // Merged meanwhile by a check that refuted it.
    cb.record_check(&refuted(p)).unwrap();
    let delta = CacheDelta {
        checks: vec![Written {
            before: None,
            after: pass(p),
        }],
        proofs: vec![Written {
            before: None,
            after: proof(p),
        }],
        ..CacheDelta::default()
    };
    absorb(&mut cb, &delta).unwrap();
    assert_failure_kept(&cb, p);
}

#[test]
fn a_modular_proof_merged_next_to_a_refutation_is_forgotten() {
    // V6 A9: a modular row is keyed by its query, so it is matched to the refuted property by
    // name. A row of another property stays.
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{LAW}\n(law other (fn (n) (eq (+ n 0) n)))"))
        .unwrap();
    let p = law(&cb);
    cb.record_check(&refuted(p)).unwrap();
    let row = modular_row;
    let delta = CacheDelta {
        checks: vec![Written {
            before: None,
            after: pass(p),
        }],
        modular_proofs: vec![
            Written {
                before: None,
                after: row(1, "refl"),
            },
            Written {
                before: None,
                after: row(2, "other"),
            },
        ],
        ..CacheDelta::default()
    };
    absorb(&mut cb, &delta).unwrap();
    assert_eq!(cb.check_record(p, None).unwrap(), Some(refuted(p)));
    assert_eq!(cb.modular_proof(Hash([1; 32])).unwrap(), None);
    assert_eq!(
        cb.modular_proof(Hash([2; 32])).unwrap(),
        Some(row(2, "other"))
    );
}

#[test]
fn a_modular_proof_in_the_image_is_forgotten_by_a_merged_refutation() {
    // The image-side twin of the test above: the row was in the image already, and the delta
    // brings only the refuting check. The row goes by name; another property's row stays.
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(&format!("{LAW}\n(law other (fn (n) (eq (+ n 0) n)))"))
        .unwrap();
    let p = law(&cb);
    cb.record_check(&pass(p)).unwrap();
    cb.record_modular_proof(&modular_row(1, "refl")).unwrap();
    cb.record_modular_proof(&modular_row(3, "refl")).unwrap();
    cb.record_modular_proof(&modular_row(2, "other")).unwrap();
    let delta = CacheDelta {
        checks: vec![Written {
            before: Some(pass(p)),
            after: refuted(p),
        }],
        ..CacheDelta::default()
    };
    absorb(&mut cb, &delta).unwrap();
    assert_eq!(cb.check_record(p, None).unwrap(), Some(refuted(p)));
    assert_eq!(cb.modular_proof(Hash([1; 32])).unwrap(), None);
    assert_eq!(cb.modular_proof(Hash([3; 32])).unwrap(), None);
    assert_eq!(
        cb.modular_proof(Hash([2; 32])).unwrap(),
        Some(modular_row(2, "other"))
    );
}
