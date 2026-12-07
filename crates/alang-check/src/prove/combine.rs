//! How `check` combines sampling and proving (A15, A16, A18): what a property's cached proof
//! says when it is planned, the attempt after sampling, and showing a valid proof on a result.

use std::time::{Duration, Instant};

use alang_store::{Codebase, EvalContext, MemberRef, PropInfo};
use alang_syntax::Diagnostic;

use super::{
    Attempt, CALL_OUT_OF_TIME, CANCELLED, Proof, ProofStatus, Prover, culprit, inputs_text,
    proof_of,
};
use crate::evidence::Evidence;
use crate::generate::Gen;
use crate::proofcache::{Cache, Proved, Row, Valid};
use crate::run::{
    CheckConfig, CheckResult, Lowered, Status, Unlowered, Warning, halted, harness_for, recordable,
    shrink_failure, to_record, verdict,
};
use crate::smtval::CtorNames;
use crate::val::{Val, args_json};

pub(crate) const SMT_MISMATCH: &str = "check.smt_mismatch";

/// The reason of an inlined proof that R9's modular mismatch (V5.1) contradicts: not kept.
pub(crate) const MODULAR_MISMATCH: &str = "the modular attempt found an encoding mismatch";

/// One `check` call's proving: its solver, and the constructor names its models are read with.
pub(crate) struct Proving {
    pub(crate) prover: Prover,
    pub(crate) names: CtorNames,
}

impl Proving {
    pub(crate) fn new(prover: Prover, cx: &EvalContext) -> Proving {
        Proving {
            prover,
            names: CtorNames::new(cx),
        }
    }
}

/// Whether a verdict of `status` with `fault` is a `false` failure: the property ran and
/// returned `false`. Only such a failure can contradict, or be refuted by, a proof.
pub(crate) fn false_failure(status: Status, fault: Option<&str>) -> bool {
    status == Status::Failed && fault.is_none()
}

fn is_false_failure(r: &CheckResult) -> bool {
    false_failure(r.status, r.fault.as_deref())
}

/// What planning knows of a property's cached proof.
pub(crate) struct PlanProof {
    /// The valid proof (A15, V6 A9), without comparing its solver.
    pub(crate) valid: Option<Valid>,
    /// `valid` was found by another solver than the running one: prove it again (A15).
    pub(crate) relabel: bool,
    /// The call cache's epoch it was decided at: once the call stores or forgets a proof, it
    /// is decided again, since a modular proof's validity rests on others' (A9).
    pub(crate) epoch: u64,
}

impl PlanProof {
    /// A valid proof that stands: no attempt is needed.
    pub(crate) fn proved(&self) -> bool {
        self.valid.is_some() && !self.relabel
    }
}

/// `p`'s cached proof against `implementation`. With `proving`, a valid row's solver is
/// compared with the running solver's label, which starts the solver (A15).
pub(crate) fn plan_proof(
    cb: &Codebase,
    cache: &mut Cache,
    p: &PropInfo,
    implementation: Option<MemberRef>,
    proving: Option<&mut Proving>,
) -> Result<PlanProof, Diagnostic> {
    let epoch = cache.epoch();
    let valid = cache.valid(cb, p, implementation)?;
    let relabel = match (&valid, proving) {
        (Some(row), Some(pv)) => pv
            .prover
            .label()
            .is_some_and(|l| row.proof.solver.as_deref() != Some(l.as_str())),
        _ => false,
    };
    Ok(PlanProof {
        valid,
        relabel,
        epoch,
    })
}

/// A result's proof field when there is no attempt to report: `status`, for `reason`.
fn unproved(status: ProofStatus, reason: impl Into<String>) -> Proof {
    Proof {
        status,
        method: None,
        solver: None,
        assumptions: Vec::new(),
        reason: Some(reason.into()),
        callees: Vec::new(),
    }
}

/// How long before the call's deadline an attempt counts as cut short by it.
const NEAR_DEADLINE: Duration = Duration::from_millis(50);

/// One property's attempt within a `check` call.
pub(crate) struct Attempting<'a> {
    pub(crate) cx: &'a EvalContext,
    pub(crate) p: &'a PropInfo,
    pub(crate) implementation: Option<MemberRef>,
    pub(crate) cfg: &'a CheckConfig,
    pub(crate) deadline: Instant,
    /// The row of the cached proof when it is another solver's (A15): forgotten if this
    /// attempt says it fails. Another solver's V5 row is proved again inline only, so that it
    /// is stored again as V5's; a modular row (V6 A9) is proved as any property is, modular
    /// first, so that it is stored again at its key under the running solver's label.
    pub(crate) relabel: Option<Row>,
}

impl Attempting<'_> {
    /// A16: proves the property after sampling (or its cached record) gave `r`, and combines
    /// the two. `lowered` is what sampling lowered the property to, if it did; otherwise it is
    /// lowered here. A refutation of a pass makes it a failure, recorded as sampling's would
    /// be; a fresh proof of a pass is `proved`, and recorded; a mismatch keeps `r`'s verdict,
    /// with a warning.
    pub(crate) fn prove(
        &self,
        cb: &mut Codebase,
        pv: &mut Proving,
        cache: &mut Cache,
        mut r: CheckResult,
        lowered: Option<Lowered>,
    ) -> Result<CheckResult, Diagnostic> {
        let Attempting {
            cx,
            p,
            implementation,
            cfg,
            deadline,
            ..
        } = *self;
        let refutable = is_false_failure(&r);
        match r.status {
            Status::Passed => {}
            _ if refutable => {}
            Status::Failed | Status::BudgetExceeded => {
                let why = "it fails when run";
                return self.finish(cb, cache, r, unproved(ProofStatus::NotAttempted, why));
            }
            _ => return Ok(r),
        }
        // Halted (between properties, or while this one was sampled): no attempt is made.
        let cancelled = || unproved(ProofStatus::Timeout, CANCELLED);
        if halted(&cfg.trial) {
            return self.finish(cb, cache, r, cancelled());
        }
        let low = match lowered {
            Some(low) => low,
            None => match harness_for(cb, cx, p, implementation, &cfg.trial, deadline)? {
                Ok(low) => low,
                Err(Unlowered::OutOfDate) => {
                    let why = "its types are out of date; see `todo`";
                    return self.finish(cb, cache, r, unproved(ProofStatus::NotAttempted, why));
                }
                // Lowering may evaluate (expansions), which the halt cuts short.
                Err(Unlowered::Failed(_)) if halted(&cfg.trial) => {
                    return self.finish(cb, cache, r, cancelled());
                }
                Err(Unlowered::Failed(_)) => {
                    let why = "it fails when run";
                    return self.finish(cb, cache, r, unproved(ProofStatus::NotAttempted, why));
                }
            },
        };
        let a = pv.prover.attempt(
            cb,
            cache,
            &pv.names,
            p,
            implementation,
            &low.harness,
            deadline,
            self.relabel == Some(Row::Plain),
        );
        let mut proof = proof_of(&a, pv.prover.running_label());
        // V5.1 R9: the modular attempt's model passes when run, and the inlined encoding calls
        // the property false there too: the encoding is wrong. Reported, and a proof from the
        // fallback is neither shown nor stored, since that pinned `sat` contradicts it.
        let modular_mismatch = pv.prover.take_mismatch();
        if let Some(m) = &modular_mismatch {
            mismatch(&mut r, m.clone());
        }
        match a {
            Attempt::Proved {
                method,
                solver,
                assumed,
                query,
                callees,
                axioms,
                note,
            } => {
                if refutable {
                    // A16/A18: a proof of a property that a concrete input fails.
                    let inputs = r.counterexample.clone().unwrap_or_default();
                    let m = pv.prover.contradiction(cb, p, &inputs, &query, &callees);
                    proof = Proof {
                        solver: Some(solver),
                        ..unproved(ProofStatus::Unknown, m.clone())
                    };
                    mismatch(&mut r, m);
                    cache.forget(cb, p, implementation, Row::Plain)?;
                    if let Some(row @ Row::Modular(_)) = self.relabel {
                        cache.forget(cb, p, implementation, row)?;
                    }
                } else if modular_mismatch.is_some() {
                    proof = unproved(ProofStatus::Unknown, MODULAR_MISMATCH);
                } else {
                    // A sabotaged encoding (a test of mismatches) proves nothing worth keeping.
                    // Nor does a proof whose requires guard was undecided (it has a note, D4): the
                    // next attempt decides the guard again. A modular proof (V6 A9) is stored by
                    // its query's key.
                    if !pv.prover.sabotaged() && note.is_none() {
                        let proved = Proved {
                            method: &method,
                            solver: &solver,
                            assumed: &assumed,
                            callees: &callees,
                            axioms: &axioms,
                            script: &query.script,
                        };
                        cache.store(cb, p, implementation, &proved)?;
                    }
                    r.evidence = Some(Evidence::Proved);
                }
            }
            Attempt::Refuted { args, trial } if !refutable => {
                let g = Gen::new(cx.env(), cx.resolver(), &low.tys);
                let (small, last) =
                    shrink_failure(&g, &low.tys, &low.harness, args, trial, cfg, deadline);
                let (status, fault) = verdict(last);
                cb.remember_counterexample(p.member, &args_json(&small))?;
                // Seed, trials, discards and evidence stay sampling's (A16).
                r.status = status;
                r.fault = fault;
                r.counterexample = Some(small.iter().map(Val::source).collect());
                if recordable(&r) {
                    cb.record_check(&to_record(p, implementation, &r))?;
                    cache.checked(is_false_failure(&r));
                }
            }
            Attempt::Mismatch(m) => mismatch(&mut r, m),
            _ => {}
        }
        self.finish(cb, cache, r, proof)
    }

    /// `r` with `proof`. Another solver's proof (A15) is kept only when this attempt proves it
    /// again, finds no solver, or is cut short by the call (its deadline or its halt); any other
    /// outcome forgets it: unknown, refuted, a mismatch, the solver's own timeout, or not
    /// attempted (say, a definedness obligation the running solver cannot discharge).
    fn finish(
        &self,
        cb: &mut Codebase,
        cache: &mut Cache,
        mut r: CheckResult,
        proof: Proof,
    ) -> Result<CheckResult, Diagnostic> {
        let cut_short = matches!(proof.reason.as_deref(), Some(CALL_OUT_OF_TIME | CANCELLED))
            || self.deadline.saturating_duration_since(Instant::now()) < NEAR_DEADLINE;
        let fails = match proof.status {
            ProofStatus::Proved | ProofStatus::NoSolver => false,
            ProofStatus::Timeout => !cut_short,
            // V5.1 R8: a vacuous proof proves nothing, so another solver's row goes too.
            ProofStatus::Unknown
            | ProofStatus::Refuted
            | ProofStatus::NotAttempted
            | ProofStatus::Vacuous => true,
        };
        if let Some(row) = self.relabel.filter(|_| fails) {
            cache.forget(cb, self.p, self.implementation, row)?;
        }
        r.proof = Some(proof);
        Ok(r)
    }
}

/// Adds the mismatch warning `m` (A18) to `r`.
fn mismatch(r: &mut CheckResult, m: String) {
    r.warnings.push(Warning {
        code: SMT_MISMATCH.into(),
        message: m,
    });
}

/// `r` shown with `valid`, its valid cached proof (see [`with_proof`]); a contradicted proof's
/// row is forgotten.
pub(crate) fn shown(
    cb: &mut Codebase,
    cache: &mut Cache,
    p: &PropInfo,
    implementation: Option<MemberRef>,
    r: CheckResult,
    valid: Option<Valid>,
) -> Result<CheckResult, Diagnostic> {
    let row = valid.as_ref().map(|v| v.row);
    let (r, contradicted) = with_proof(cb, p, r, valid.map(|v| v.proof));
    if let Some(row) = row.filter(|_| contradicted) {
        cache.forget(cb, p, implementation, row)?;
    }
    Ok(r)
}

/// `r` with `proof`, the valid cached proof of its property, if any (A16): a pass is
/// `proved`, with the proof's details. A `false` failure contradicts the proof: it gets a
/// mismatch warning and an `unknown` proof, and `true` says the row should be forgotten.
pub(crate) fn with_proof(
    cb: &Codebase,
    p: &PropInfo,
    mut r: CheckResult,
    proof: Option<Proof>,
) -> (CheckResult, bool) {
    let Some(proof) = proof else {
        return (r, false);
    };
    if r.status == Status::Passed {
        r.evidence = Some(Evidence::Proved);
        r.proof = Some(proof);
        return (r, false);
    }
    if !is_false_failure(&r) {
        return (r, false);
    }
    let inputs = r.counterexample.clone().unwrap_or_default();
    let m = format!(
        "a cached proof ({} with {}) says it holds, but it is false when run at ({}), so {}; proof abandoned",
        proof.method.as_deref().unwrap_or("smt"),
        proof.solver.as_deref().unwrap_or("a solver"),
        inputs_text(cb, p, &inputs),
        culprit(&proof.callees)
    );
    r.proof = Some(Proof {
        solver: proof.solver,
        ..unproved(ProofStatus::Unknown, m.clone())
    });
    mismatch(&mut r, m);
    (r, true)
}
