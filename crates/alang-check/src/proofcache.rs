//! Cached proofs (A14, A15): a [`ProofRecord`] as a [`Proof`], and whether it still holds.
//!
//! A row is keyed by the property and implementation members, whose hashes cover all the code
//! and data they reach. It is valid while its encoding is the current one and every assumption
//! it rests on is still made, non-stale, for the same member. Validity needs no solver.

use alang_store::{Assumption, Codebase, Hash, MemberRef, ProofRecord, PropInfo};
use alang_syntax::Diagnostic;

use crate::prove::{Proof, ProofStatus, assumption_names};

/// The assumptions `cb` makes now that are not stale: what a cached proof may rest on. Load
/// once per `check`/`cached` call.
pub(crate) fn active(cb: &Codebase) -> Result<Vec<Assumption>, Diagnostic> {
    Ok(cb.assumptions()?.into_iter().filter(|a| !a.stale).collect())
}

/// The valid proof of `p` against `implementation` (A15), or `None`. The caller compares its
/// `solver` with a running solver's label, which this never starts.
pub(crate) fn valid(
    cb: &Codebase,
    active: &[Assumption],
    p: &PropInfo,
    implementation: Option<MemberRef>,
) -> Result<Option<Proof>, Diagnostic> {
    let Some(row) = cb.proof_record(p.member, implementation)? else {
        return Ok(None);
    };
    if row.encoding != alang_smt::ENCODING_VERSION {
        return Ok(None);
    }
    let Some(assumed) = parse(&row.assumptions) else {
        return Ok(None);
    };
    if !assumed
        .iter()
        .all(|(n, at)| active.iter().any(|a| a.name == *n && a.at == *at))
    {
        return Ok(None);
    }
    let assumptions = assumption_names(assumed.iter().map(|(n, _)| n.as_str()));
    Ok(Some(Proof {
        status: ProofStatus::Proved,
        method: Some(row.method),
        solver: Some(row.solver),
        assumptions,
        reason: None,
        callees: Vec::new(),
    }))
}

/// Records a proof of `p` against `implementation` by `method` with `solver`, resting on the
/// assumptions `assumed` (`(name, at)`, A26).
pub(crate) fn store(
    cb: &mut Codebase,
    p: &PropInfo,
    implementation: Option<MemberRef>,
    method: &str,
    solver: &str,
    assumed: &[(String, MemberRef)],
) -> Result<(), Diagnostic> {
    cb.record_proof(&ProofRecord {
        prop: p.member,
        implementation,
        method: method.into(),
        solver: solver.into(),
        encoding: alang_smt::ENCODING_VERSION,
        assumptions: render(assumed),
    })
}

/// `[["name","<hash hex>",idx],…]` (A14).
fn render(assumed: &[(String, MemberRef)]) -> String {
    let rows: Vec<(&str, String, u32)> = assumed
        .iter()
        .map(|(n, at)| (n.as_str(), at.hash.to_string(), at.idx))
        .collect();
    // Never a fallback such as `[]`: that would store a conditional proof as unconditional.
    serde_json::to_string(&rows).expect("strings and integers always serialise")
}

/// The assumptions [`render`] wrote, or `None` for a row it did not write.
fn parse(s: &str) -> Option<Vec<(String, MemberRef)>> {
    let rows: Vec<(String, String, u32)> = serde_json::from_str(s).ok()?;
    rows.into_iter()
        .map(|(n, h, idx)| {
            Some((
                n,
                MemberRef {
                    hash: Hash::from_hex(&h)?,
                    idx,
                },
            ))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn assumptions_round_trip_and_junk_is_not_trusted() {
        let at = MemberRef {
            hash: Hash([7; 32]),
            idx: 2,
        };
        let a = vec![("gcd".to_string(), at)];
        assert_eq!(parse(&render(&a)), Some(a));
        assert_eq!(parse(&render(&[])), Some(Vec::new()));
        assert_eq!(parse("[]"), Some(Vec::new()));
        for junk in ["", "{}", r#"[["gcd","zz",0]]"#, r#"[["gcd"]]"#] {
            assert_eq!(parse(junk), None, "{junk}");
        }
    }
}
