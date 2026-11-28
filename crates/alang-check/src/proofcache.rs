//! Cached proofs (A14, A15): a [`ProofRecord`] as a [`Proof`], and whether it still holds;
//! V6 (A9) adds modular proofs, cached by their query.
//!
//! A V5 row is keyed by the property and implementation members, whose hashes cover all the
//! code and data they reach. A modular row is keyed by the hash of its query's text, so it
//! holds while the callees' interfaces still give that exact query. Either is valid while its
//! encoding is the current one and every assumption it rests on is still made, non-stale, for
//! the same member. Validity needs no solver.

use alang_store::{Assumption, Codebase, Hash, MemberRef, ModularRecord, ProofRecord, PropInfo};
use alang_syntax::Diagnostic;

use crate::prove::{Interfaces, Memo, Pair, Proof, ProofStatus, assumption_names, modular_key_of};

/// The assumptions `cb` makes now that are not stale: what a cached proof may rest on. Load
/// once per `check`/`cached` call.
pub(crate) fn active(cb: &Codebase) -> Result<Vec<Assumption>, Diagnostic> {
    Ok(cb.assumptions()?.into_iter().filter(|a| !a.stale).collect())
}

/// A proof an attempt found, to store.
pub(crate) struct Proved<'a> {
    /// `smt`, or `induction on xs`.
    pub(crate) method: &'a str,
    pub(crate) solver: &'a str,
    /// The assumptions it rests on, `(name, at)` (A26).
    pub(crate) assumed: &'a [(String, MemberRef)],
    /// The abstracted callees (V6): empty unless it is modular.
    pub(crate) callees: &'a [String],
    /// Its plain query's script, whose hash keys a modular proof (A9).
    pub(crate) script: &'a str,
}

/// Which row a valid proof was read from: what forgetting it deletes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Row {
    /// V5's `proofs` row of the (property, implementation) pair.
    Plain,
    /// A `modular_proofs` row (V6 A9), by its query's key.
    Modular(Hash),
}

/// A valid cached proof, and the row it was read from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Valid {
    pub(crate) proof: Proof,
    pub(crate) row: Row,
}

/// One `check`/`cached`/`cached_all` call's view of the proof cache: the assumptions made, and
/// the validity memo (A9), which every proof stored or forgotten through it drops, since a
/// proof's validity may rest on any other.
pub(crate) struct Cache {
    active: Vec<Assumption>,
    memo: Memo,
    /// How many proofs this call has stored or forgotten: a validity decided at another epoch
    /// may be stale.
    epoch: u64,
}

impl Cache {
    pub(crate) fn load(cb: &Codebase) -> Result<Cache, Diagnostic> {
        Ok(Cache {
            active: active(cb)?,
            memo: Memo::default(),
            epoch: 0,
        })
    }

    /// Changes whenever a proof is stored or forgotten through this cache.
    pub(crate) fn epoch(&self) -> u64 {
        self.epoch
    }

    /// A checks row was recorded; `refuted`: it is a `false` failure, which makes that prop no
    /// axiom (`Interfaces::refuted`), so validity decided before it may be stale.
    pub(crate) fn checked(&mut self, refuted: bool) {
        if refuted {
            self.changed();
        }
    }

    fn changed(&mut self) {
        self.memo.clear();
        self.epoch += 1;
    }

    /// The valid proof of `p` against `implementation` (A15, V6 A9), or `None`. The caller
    /// compares its `solver` with a running solver's label, which this never starts. A modular
    /// row's validity runs mono and the encoder: on an [`alang_smt::STACK`]-sized stack.
    pub(crate) fn valid(
        &mut self,
        cb: &Codebase,
        p: &PropInfo,
        implementation: Option<MemberRef>,
    ) -> Result<Option<Valid>, Diagnostic> {
        self.interfaces(cb, Vec::new()).validity(p, implementation)
    }

    /// The callees' interfaces for deciding validity below `ancestors` (A6, A9).
    pub(crate) fn interfaces<'a>(
        &'a mut self,
        cb: &'a Codebase,
        ancestors: Vec<Pair>,
    ) -> Interfaces<'a> {
        Interfaces::new(cb, &self.active, ancestors, &mut self.memo)
    }

    /// Records `proved`, a proof of `p` against `implementation`. A modular proof (`callees`
    /// non-empty) is recorded by the key of its plain query (A9), replacing any row of that key
    /// (so another solver's row gets this solver's label); any other in V5's table.
    pub(crate) fn store(
        &mut self,
        cb: &mut Codebase,
        p: &PropInfo,
        implementation: Option<MemberRef>,
        proved: &Proved<'_>,
    ) -> Result<(), Diagnostic> {
        let Proved {
            method,
            solver,
            assumed,
            callees,
            script,
        } = *proved;
        self.changed();
        if callees.is_empty() {
            return cb.record_proof(&ProofRecord {
                prop: p.member,
                implementation,
                method: method.into(),
                solver: solver.into(),
                encoding: alang_smt::ENCODING_VERSION,
                assumptions: render(assumed),
            });
        }
        cb.record_modular_proof(&ModularRecord {
            key: modular_key_of(script),
            prop_name: p.name.clone(),
            method: method.into(),
            solver: solver.into(),
            encoding: alang_smt::ENCODING_VERSION,
            assumptions: render(assumed),
            callees: serde_json::to_string(callees).expect("strings always serialise"),
        })
    }

    /// Forgets `row`, a proof of `p` against `implementation`.
    pub(crate) fn forget(
        &mut self,
        cb: &mut Codebase,
        p: &PropInfo,
        implementation: Option<MemberRef>,
        row: Row,
    ) -> Result<(), Diagnostic> {
        self.changed();
        match row {
            Row::Plain => cb.forget_proof(p.member, implementation),
            Row::Modular(key) => cb.forget_modular_proof(key),
        }
    }
}

/// The valid V5 proof of `p` against `implementation` (A15), or `None`.
pub(crate) fn plain_valid(
    cb: &Codebase,
    active: &[Assumption],
    p: &PropInfo,
    implementation: Option<MemberRef>,
) -> Result<Option<Proof>, Diagnostic> {
    let Some(row) = cb.proof_record(p.member, implementation)? else {
        return Ok(None);
    };
    Ok(
        valid_assumptions(row.encoding, &row.assumptions, active).map(|assumptions| Proof {
            status: ProofStatus::Proved,
            method: Some(row.method),
            solver: Some(row.solver),
            assumptions,
            reason: None,
            callees: Vec::new(),
        }),
    )
}

/// The display names of a row's assumptions, when the row (made under `encoding`, resting on
/// `assumptions` as [`render`] wrote them) is valid now (A15): `None` when it is not.
pub(crate) fn valid_assumptions(
    encoding: u32,
    assumptions: &str,
    active: &[Assumption],
) -> Option<Vec<String>> {
    if encoding != alang_smt::ENCODING_VERSION {
        return None;
    }
    let assumed = parse(assumptions)?;
    assumed
        .iter()
        .all(|(n, at)| active.iter().any(|a| a.name == *n && a.at == *at))
        .then(|| assumption_names(assumed.iter().map(|(n, _)| n.as_str())))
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
