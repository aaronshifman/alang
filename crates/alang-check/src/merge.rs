//! Merging what a check wrote on a snapshot back into the image (C5b): of two rows for the same
//! property and implementation, a counterexample beats a pass, and of two passes the stronger
//! evidence wins.

use std::collections::BTreeSet;

use alang_store::{CacheDelta, CheckRecord, Codebase};
use alang_syntax::Diagnostic;

use crate::evidence::Evidence;
use crate::prove::combine::false_failure;
use crate::run::{Status, runnable, stale_sampled_pass};

/// A pass's rank: any pass beats a sampled pass by an older generator (N5a A2), then the
/// stronger evidence, then more trials.
fn rank(r: &CheckRecord) -> (bool, (u8, u32), u32) {
    (
        !stale_sampled_pass(r),
        Evidence::from_parts(&r.evidence, r.bound, r.complete).strength(),
        r.trials,
    )
}

fn passed(r: &CheckRecord) -> bool {
    r.status == "passed"
}

/// A failure with a counterexample: an input the property is false on.
fn refuted(r: &CheckRecord) -> bool {
    r.status == "failed" && r.counterexample.is_some()
}

/// Whether one of the two rows is a pass and the other a failure with a counterexample. Rows
/// are keyed by hashes only, not trials, seed or limits, so this can happen: the pass may have
/// run fewer trials or another seed.
fn contradicts(a: &CheckRecord, b: &CheckRecord) -> bool {
    (passed(a) && refuted(b)) || (refuted(a) && passed(b))
}

/// Whether `incoming` replaces `current`, a row for the same key that another check wrote
/// meanwhile. A failure with a counterexample beats a pass, whichever side it is on. Of two
/// passes, a sampled pass by an older generator loses to any other; then the stronger evidence
/// (then more trials) wins: proved, then exhaustive (complete, then the larger bound), sampled,
/// example. A tie, or any other pair, goes to the newer row,
/// `incoming`.
pub fn prefer_incoming(current: &CheckRecord, incoming: &CheckRecord) -> bool {
    if contradicts(current, incoming) {
        return refuted(incoming);
    }
    if passed(current) && passed(incoming) {
        return rank(incoming) >= rank(current);
    }
    true
}

/// Merges `delta`, what a check wrote on a snapshot of `cb`, into `cb` in one savepoint (see
/// [`Codebase::merge_cache`] and [`prefer_incoming`]), with the unnamed laws (round-trip laws,
/// A8) its rows are about. Returns an `internal` note for each key
/// where a counterexample met a pass; the failure is kept.
///
/// Then, for each key the delta touched, a proof next to a `false` failure (a refutation, which
/// may have met a concurrently merged proof) is forgotten, as a check forgets a contradicted
/// proof (A16); so is a modular proof the delta wrote (V6 A9) of a property, by name, that is
/// now such a failure. This runs after the merge's savepoint, not inside it: if it fails, the
/// merge stands and the proof stays, and reading the result still reports the contradiction.
pub fn absorb(cb: &mut Codebase, delta: &CacheDelta) -> Result<Vec<Diagnostic>, Diagnostic> {
    let mut notes = Vec::new();
    cb.merge_cache(delta, |current, incoming| {
        if contradicts(current, incoming) {
            let implementation = current
                .implementation
                .map_or_else(|| "none".to_string(), |i| i.hash.short());
            notes.push(Diagnostic::new(
                "internal",
                format!(
                    "property {} (implementation {implementation}): a counterexample contradicts \
                     a pass, which may have used fewer trials or another seed; the failure is kept",
                    current.prop.hash.short(),
                ),
            ));
        }
        prefer_incoming(current, incoming)
    })?;
    forget_contradicted(cb, delta)?;
    Ok(notes)
}

/// Forgets the proof of each key in `delta`'s checks and proofs whose checks row in `cb` is a
/// `false` failure (A16).
fn forget_contradicted(cb: &mut Codebase, delta: &CacheDelta) -> Result<(), Diagnostic> {
    let keys: BTreeSet<_> = delta
        .checks
        .iter()
        .map(|w| (w.after.prop, w.after.implementation))
        .chain(
            delta
                .proofs
                .iter()
                .map(|w| (w.after.prop, w.after.implementation)),
        )
        .collect();
    // A modular row (V6 A9) is keyed by its query, not by the pair, so a refuted property's
    // modular rows are found by its name: all of them go (deciding which is valid would need
    // mono; dropping one that is not loses only a cache entry).
    let mut props = None;
    for (prop, implementation) in keys {
        let refuted = cb
            .check_record(prop, implementation)?
            .is_some_and(|r| false_failure(Status::parse(&r.status), r.fault.as_deref()));
        if !refuted {
            continue;
        }
        if cb.proof_record(prop, implementation)?.is_some() {
            cb.forget_proof(prop, implementation)?;
        }
        let props = match &mut props {
            Some(ps) => ps,
            None => props.insert(cb.props()?),
        };
        // Every name of the member: equal bodies are one member.
        for p in props.iter().filter(|p| p.member == prop) {
            if cb.has_modular_proofs_for(&p.name)? {
                cb.forget_modular_proofs_for(&p.name)?;
            }
        }
    }
    // And a modular row the delta wrote goes when its property is now a `false` failure
    // against its current implementation.
    for w in &delta.modular_proofs {
        let props = match &mut props {
            Some(ps) => ps,
            None => props.insert(cb.props()?),
        };
        let Some(p) = props.iter().find(|p| p.name == w.after.prop_name) else {
            continue;
        };
        let Ok(implementation) = runnable(p, &cb.implementation(p)?) else {
            continue;
        };
        let refuted = cb
            .check_record(p.member, implementation)?
            .is_some_and(|r| false_failure(Status::parse(&r.status), r.fault.as_deref()));
        if refuted && cb.modular_proof(w.after.key)?.is_some() {
            cb.forget_modular_proof(w.after.key)?;
        }
    }
    Ok(())
}
