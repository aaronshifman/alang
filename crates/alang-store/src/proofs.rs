//! Cached proofs (V5): one row per (property, implementation), next to `checks`. Cache only:
//! never exported, so an imported image is re-proved.

use alang_syntax::Diagnostic;
use rusqlite::{Connection, OptionalExtension, Row, params};

use crate::codebase::Codebase;
use crate::db::{DbResult, MemberRef, impl_key, impl_of, internal, member_at};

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

/// The row `r` (its columns from `at`: method, solver, encoding, assumptions) as a record.
fn proof_at(
    r: &Row,
    at: usize,
    prop: MemberRef,
    implementation: Option<MemberRef>,
) -> rusqlite::Result<ProofRecord> {
    Ok(ProofRecord {
        prop,
        implementation,
        method: r.get(at)?,
        solver: r.get(at + 1)?,
        encoding: r.get(at + 2)?,
        assumptions: r.get(at + 3)?,
    })
}

pub(crate) fn get_proof(
    conn: &Connection,
    prop: MemberRef,
    implementation: Option<MemberRef>,
) -> DbResult<Option<ProofRecord>> {
    let (ih, ii) = impl_key(implementation);
    conn.query_row(
        "SELECT method, solver, encoding, assumptions FROM proofs
         WHERE prop_hash = ?1 AND prop_idx = ?2 AND impl_hash = ?3 AND impl_idx = ?4",
        params![&prop.hash.0[..], prop.idx, ih, ii],
        |r| proof_at(r, 0, prop, implementation),
    )
    .optional()
    .map_err(internal)
}

pub(crate) fn put_proof(conn: &Connection, r: &ProofRecord) -> DbResult<()> {
    let (ih, ii) = impl_key(r.implementation);
    conn.execute(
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

pub(crate) fn delete_proof(
    conn: &Connection,
    prop: MemberRef,
    implementation: Option<MemberRef>,
) -> DbResult<()> {
    let (ih, ii) = impl_key(implementation);
    conn.execute(
        "DELETE FROM proofs
         WHERE prop_hash = ?1 AND prop_idx = ?2 AND impl_hash = ?3 AND impl_idx = ?4",
        params![&prop.hash.0[..], prop.idx, ih, ii],
    )
    .map_err(internal)?;
    Ok(())
}

/// Every cached proof, oldest first.
pub(crate) fn all_proofs(conn: &Connection) -> DbResult<Vec<ProofRecord>> {
    let mut stmt = conn
        .prepare(
            "SELECT prop_hash, prop_idx, impl_hash, impl_idx, method, solver, encoding, assumptions
             FROM proofs ORDER BY rowid",
        )
        .map_err(internal)?;
    stmt.query_map([], |r| proof_at(r, 4, member_at(r, 0)?, impl_of(r, 2)?))
        .and_then(|rows| rows.collect())
        .map_err(internal)
}

impl Codebase {
    /// The cached proof of `prop` against `implementation` (`None` for a law), if any.
    pub fn proof_record(
        &self,
        prop: MemberRef,
        implementation: Option<MemberRef>,
    ) -> Result<Option<ProofRecord>, Diagnostic> {
        get_proof(&self.conn, prop, implementation)
    }

    /// Records (or replaces) the proof `r`.
    pub fn record_proof(&mut self, r: &ProofRecord) -> Result<(), Diagnostic> {
        put_proof(&self.conn, r)
    }

    /// Drops the cached proof of `prop` against `implementation`, if any.
    pub fn forget_proof(
        &mut self,
        prop: MemberRef,
        implementation: Option<MemberRef>,
    ) -> Result<(), Diagnostic> {
        delete_proof(&self.conn, prop, implementation)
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
