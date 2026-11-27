//! Cached proofs (V5): one row per (property, implementation), next to `checks`. Cache only:
//! never exported, so an imported image is re-proved.

use alang_syntax::Diagnostic;
use rusqlite::{OptionalExtension, params};

use crate::codebase::Codebase;
use crate::db::{MemberRef, impl_key, internal};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofRecord {
    /// The property (a spec's property, or a law) that was proved.
    pub prop: MemberRef,
    /// What a spec's property was proved against; `None` for a law.
    pub implementation: Option<MemberRef>,
    /// How: `smt`, or `induction on xs`.
    pub method: String,
    /// The solver's label, such as `z3 5.4.1`.
    pub solver: String,
    /// The encoding version the proof was made under; another one is not trusted.
    pub encoding: u32,
    /// Opaque to the store (alang-check writes JSON).
    pub assumptions: String,
}

impl Codebase {
    /// The cached proof of `prop` against `implementation` (`None` for a law), if any.
    pub fn proof_record(
        &self,
        prop: MemberRef,
        implementation: Option<MemberRef>,
    ) -> Result<Option<ProofRecord>, Diagnostic> {
        let (ih, ii) = impl_key(implementation);
        self.conn
            .query_row(
                "SELECT method, solver, encoding, assumptions FROM proofs
                 WHERE prop_hash = ?1 AND prop_idx = ?2 AND impl_hash = ?3 AND impl_idx = ?4",
                params![&prop.hash.0[..], prop.idx, ih, ii],
                |r| {
                    Ok(ProofRecord {
                        prop,
                        implementation,
                        method: r.get(0)?,
                        solver: r.get(1)?,
                        encoding: r.get(2)?,
                        assumptions: r.get(3)?,
                    })
                },
            )
            .optional()
            .map_err(internal)
    }

    /// Records (or replaces) the proof `r`.
    pub fn record_proof(&mut self, r: &ProofRecord) -> Result<(), Diagnostic> {
        let (ih, ii) = impl_key(r.implementation);
        self.conn
            .execute(
                "INSERT OR REPLACE INTO proofs
                 (prop_hash, prop_idx, impl_hash, impl_idx, method, solver, encoding, assumptions)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)",
                params![
                    &r.prop.hash.0[..],
                    r.prop.idx,
                    ih,
                    ii,
                    r.method,
                    r.solver,
                    r.encoding,
                    r.assumptions
                ],
            )
            .map_err(internal)?;
        Ok(())
    }

    /// Drops the cached proof of `prop` against `implementation`, if any.
    pub fn forget_proof(
        &mut self,
        prop: MemberRef,
        implementation: Option<MemberRef>,
    ) -> Result<(), Diagnostic> {
        let (ih, ii) = impl_key(implementation);
        self.conn
            .execute(
                "DELETE FROM proofs
                 WHERE prop_hash = ?1 AND prop_idx = ?2 AND impl_hash = ?3 AND impl_idx = ?4",
                params![&prop.hash.0[..], prop.idx, ih, ii],
            )
            .map_err(internal)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::Hash;

    fn m(b: u8, idx: u32) -> MemberRef {
        MemberRef {
            hash: Hash([b; 32]),
            idx,
        }
    }

    fn rec(prop: MemberRef, implementation: Option<MemberRef>, solver: &str) -> ProofRecord {
        ProofRecord {
            prop,
            implementation,
            method: "smt".into(),
            solver: solver.into(),
            encoding: 1,
            assumptions: "[]".into(),
        }
    }

    #[test]
    fn proofs_round_trip_replace_and_forget() {
        let mut c = Codebase::open_in_memory().unwrap();
        let (p, i) = (m(1, 0), Some(m(2, 3)));
        assert_eq!(c.proof_record(p, i).unwrap(), None);
        c.record_proof(&rec(p, i, "z3 1")).unwrap();
        assert_eq!(c.proof_record(p, i).unwrap(), Some(rec(p, i, "z3 1")));
        // Another implementation, and the law key (no implementation), are separate rows.
        assert_eq!(c.proof_record(p, Some(m(2, 4))).unwrap(), None);
        assert_eq!(c.proof_record(p, None).unwrap(), None);
        let law = ProofRecord {
            method: "induction on xs".into(),
            encoding: 7,
            assumptions: r#"[["gcd","00",0]]"#.into(),
            ..rec(p, None, "cvc5 1.2")
        };
        c.record_proof(&law).unwrap();
        assert_eq!(c.proof_record(p, None).unwrap(), Some(law.clone()));
        // Replace.
        c.record_proof(&rec(p, i, "z3 2")).unwrap();
        assert_eq!(c.proof_record(p, i).unwrap(), Some(rec(p, i, "z3 2")));
        // Forget one; the other stays. Forgetting nothing is fine.
        c.forget_proof(p, i).unwrap();
        assert_eq!(c.proof_record(p, i).unwrap(), None);
        assert_eq!(c.proof_record(p, None).unwrap(), Some(law));
        c.forget_proof(p, i).unwrap();
    }
}
