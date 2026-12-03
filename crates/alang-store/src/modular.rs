//! Cached modular proofs (V6 A9): one row per proved query, keyed by the hash of the query's
//! text, so a proof survives any change that leaves the query identical (a callee's body, when
//! its signature and proved props stay the same). Cache only: never exported, like `proofs`.

use alang_syntax::Diagnostic;
use rusqlite::{Connection, OptionalExtension, Row, params};

use crate::codebase::Codebase;
use crate::db::{DbResult, internal};
use crate::hash::Hash;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModularRecord {
    /// The hash of the proved query (alang-check computes it).
    pub key: Hash,
    /// The property's or law's name (`target/prop`, or the law): it only gates lookups.
    pub prop_name: String,
    /// How: `smt`, or `induction on xs`.
    pub method: String,
    /// The solver's label, such as `z3 5.4.1`.
    pub solver: String,
    /// The encoding version the proof was made under; another one is not trusted.
    pub encoding: u32,
    /// Opaque to the store (alang-check writes JSON, as for `proofs`).
    pub assumptions: String,
    /// JSON array of the callees' names.
    pub callees: String,
    /// The axioms the proof used (V5.1 item 4), opaque to the store (alang-check writes JSON
    /// pairs of callee and prop members): `''` on a row from before V5.1.
    pub axioms: String,
}

const FIELDS: &str = "key, prop_name, method, solver, encoding, assumptions, callees, axioms";

fn record_at(r: &Row) -> rusqlite::Result<ModularRecord> {
    Ok(ModularRecord {
        key: Hash(r.get(0)?),
        prop_name: r.get(1)?,
        method: r.get(2)?,
        solver: r.get(3)?,
        encoding: r.get(4)?,
        assumptions: r.get(5)?,
        callees: r.get(6)?,
        axioms: r.get(7)?,
    })
}

pub(crate) fn get_modular(conn: &Connection, key: Hash) -> DbResult<Option<ModularRecord>> {
    conn.query_row(
        &format!("SELECT {FIELDS} FROM modular_proofs WHERE key = ?1"),
        params![&key.0[..]],
        record_at,
    )
    .optional()
    .map_err(internal)
}

pub(crate) fn put_modular(conn: &Connection, r: &ModularRecord) -> DbResult<()> {
    conn.execute(
        &format!(
            "INSERT OR REPLACE INTO modular_proofs ({FIELDS}) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)"
        ),
        params![
            &r.key.0[..],
            r.prop_name,
            r.method,
            r.solver,
            r.encoding,
            r.assumptions,
            r.callees,
            r.axioms
        ],
    )
    .map_err(internal)?;
    Ok(())
}

pub(crate) fn delete_modular(conn: &Connection, key: Hash) -> DbResult<()> {
    conn.execute(
        "DELETE FROM modular_proofs WHERE key = ?1",
        params![&key.0[..]],
    )
    .map_err(internal)?;
    Ok(())
}

/// Every cached modular proof, oldest first.
pub(crate) fn all_modular(conn: &Connection) -> DbResult<Vec<ModularRecord>> {
    let mut stmt = conn
        .prepare(&format!(
            "SELECT {FIELDS} FROM modular_proofs ORDER BY rowid"
        ))
        .map_err(internal)?;
    stmt.query_map([], record_at)
        .and_then(|rows| rows.collect())
        .map_err(internal)
}

impl Codebase {
    /// The cached modular proof of the query `key`, if any.
    pub fn modular_proof(&self, key: Hash) -> Result<Option<ModularRecord>, Diagnostic> {
        get_modular(&self.conn, key)
    }

    /// Whether any modular proof of the property or law `prop_name` is cached: when there is
    /// none, its modular validity needs no query to be built.
    pub fn has_modular_proofs_for(&self, prop_name: &str) -> Result<bool, Diagnostic> {
        self.conn
            .query_row(
                "SELECT EXISTS (SELECT 1 FROM modular_proofs WHERE prop_name = ?1)",
                params![prop_name],
                |r| r.get(0),
            )
            .map_err(internal)
    }

    /// The modular proofs of the property or law `prop_name`, newest first, at most `limit`:
    /// the rows its validity may rebuild from their axioms (V5.1 item 4).
    pub fn modular_proofs_for(
        &self,
        prop_name: &str,
        limit: usize,
    ) -> Result<Vec<ModularRecord>, Diagnostic> {
        let limit = i64::try_from(limit).unwrap_or(i64::MAX);
        let mut stmt = self
            .conn
            .prepare(&format!(
                "SELECT {FIELDS} FROM modular_proofs WHERE prop_name = ?1 ORDER BY rowid DESC LIMIT ?2"
            ))
            .map_err(internal)?;
        stmt.query_map(params![prop_name, limit], record_at)
            .and_then(|rows| rows.collect())
            .map_err(internal)
    }

    /// Whether any modular proof is cached at all.
    pub fn has_modular_proofs(&self) -> Result<bool, Diagnostic> {
        self.conn
            .query_row("SELECT EXISTS (SELECT 1 FROM modular_proofs)", [], |r| {
                r.get(0)
            })
            .map_err(internal)
    }

    /// Records (or replaces) the modular proof `r`.
    pub fn record_modular_proof(&mut self, r: &ModularRecord) -> Result<(), Diagnostic> {
        put_modular(&self.conn, r)
    }

    /// Drops the cached modular proof of the query `key`, if any.
    pub fn forget_modular_proof(&mut self, key: Hash) -> Result<(), Diagnostic> {
        delete_modular(&self.conn, key)
    }

    /// Drops every cached modular proof of the property or law `prop_name`: what a refutation
    /// of it contradicts, whichever query each was proved by.
    pub fn forget_modular_proofs_for(&mut self, prop_name: &str) -> Result<(), Diagnostic> {
        self.conn
            .execute(
                "DELETE FROM modular_proofs WHERE prop_name = ?1",
                params![prop_name],
            )
            .map_err(internal)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rec(k: u8, name: &str, solver: &str) -> ModularRecord {
        ModularRecord {
            key: Hash([k; 32]),
            prop_name: name.into(),
            method: "induction on xs".into(),
            solver: solver.into(),
            encoding: 1,
            assumptions: "[]".into(),
            callees: "[\"append\"]".into(),
            axioms: String::new(),
        }
    }

    #[test]
    fn modular_proofs_round_trip_replace_and_forget() {
        let mut c = Codebase::open_in_memory().unwrap();
        let k = Hash([1; 32]);
        assert_eq!(c.modular_proof(k).unwrap(), None);
        assert!(!c.has_modular_proofs().unwrap());
        assert!(!c.has_modular_proofs_for("rev/len").unwrap());
        c.record_modular_proof(&rec(1, "rev/len", "z3 1")).unwrap();
        c.record_modular_proof(&rec(2, "uses", "z3 1")).unwrap();
        assert_eq!(c.modular_proof(k).unwrap(), Some(rec(1, "rev/len", "z3 1")));
        assert!(c.has_modular_proofs().unwrap());
        assert!(c.has_modular_proofs_for("rev/len").unwrap());
        assert!(!c.has_modular_proofs_for("rev/other").unwrap());
        // Replace.
        c.record_modular_proof(&rec(1, "rev/len", "z3 2")).unwrap();
        assert_eq!(c.modular_proof(k).unwrap(), Some(rec(1, "rev/len", "z3 2")));
        assert_eq!(all_modular(&c.conn).unwrap().len(), 2);
        // Forget one; the other stays. Forgetting nothing is fine.
        c.forget_modular_proof(k).unwrap();
        assert_eq!(c.modular_proof(k).unwrap(), None);
        assert!(!c.has_modular_proofs_for("rev/len").unwrap());
        assert!(c.has_modular_proofs().unwrap());
        c.forget_modular_proof(k).unwrap();
        assert_eq!(all_modular(&c.conn).unwrap(), vec![rec(2, "uses", "z3 1")]);
        // Forgetting by name drops every row of that name, and no other.
        c.record_modular_proof(&rec(3, "uses", "z3 1")).unwrap();
        c.record_modular_proof(&rec(4, "rev/len", "z3 1")).unwrap();
        c.forget_modular_proofs_for("uses").unwrap();
        assert_eq!(
            all_modular(&c.conn).unwrap(),
            vec![rec(4, "rev/len", "z3 1")]
        );
    }

    #[test]
    fn modular_proofs_are_not_exported() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(law refl (fn (x) (eq x x)))").unwrap();
        c.record_modular_proof(&rec(1, "refl", "z3 1")).unwrap();
        // Export is the sources; an image imported from them has no modular proof to trust.
        let srcs = c.sources().unwrap();
        let mut d = Codebase::open_in_memory().unwrap();
        d.import_batches(&srcs.iter().map(|s| s.source.as_str()).collect::<Vec<_>>())
            .unwrap();
        assert_eq!(d.props().unwrap().len(), 1);
        assert!(!d.has_modular_proofs().unwrap());
    }
}
