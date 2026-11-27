//! V5 on C5b: a refutation merged next to a proof of the same property keeps the failure, and
//! reading the result reports the contradiction (A16).

use alang_check::{ProofStatus, Status, absorb, cached};
use alang_store::{CacheDelta, CheckRecord, Codebase, MemberRef, ProofRecord, Written};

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

/// The failure stands, the proof is still there, and reading reports the contradiction.
fn assert_failure_kept(cb: &Codebase, p: MemberRef) {
    assert_eq!(cb.check_record(p, None).unwrap(), Some(refuted(p)));
    assert_eq!(cb.proof_record(p, None).unwrap(), Some(proof(p)));
    let rs = cached(cb, "refl").unwrap();
    assert_eq!(rs[0].status, Status::Failed, "{rs:#?}");
    assert!(
        rs[0]
            .warnings
            .iter()
            .any(|w| w.code == "check.smt_mismatch"),
        "{rs:#?}"
    );
    assert_eq!(
        rs[0].proof.as_ref().map(|p| p.status),
        Some(ProofStatus::Unknown)
    );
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
