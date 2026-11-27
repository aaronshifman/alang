//! Cached call-site precondition checks (V6 A12): one row per caller and key, the key covering
//! the requires rows its call sites check, so a row is reused while neither the caller's code
//! nor its callees' requires rows change. Cache only: never exported, like `proofs`.

use alang_syntax::Diagnostic;
use rusqlite::{Connection, OptionalExtension, Row, params};

use crate::codebase::Codebase;
use crate::db::{DbResult, MemberRef, internal, member_at};
use crate::hash::Hash;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreconditionRecord {
    /// The caller: a spec's implementation, whose own body holds the call sites.
    pub caller: MemberRef,
    /// The hash of the encoding version and the sites' requires members (alang-check
    /// computes it).
    pub key: Hash,
    /// The solver's label, such as `z3 5.4.1`.
    pub solver: String,
    /// The encoding version the checks were made under.
    pub encoding: u32,
    /// JSON array of the warnings' messages (empty: every call site is safe).
    pub warnings: String,
}

const FIELDS: &str = "caller_hash, caller_idx, key, solver, encoding, warnings";

fn record_at(r: &Row) -> rusqlite::Result<PreconditionRecord> {
    Ok(PreconditionRecord {
        caller: member_at(r, 0)?,
        key: Hash(r.get(2)?),
        solver: r.get(3)?,
        encoding: r.get(4)?,
        warnings: r.get(5)?,
    })
}

pub(crate) fn get_precondition(
    conn: &Connection,
    caller: MemberRef,
    key: Hash,
) -> DbResult<Option<PreconditionRecord>> {
    conn.query_row(
        &format!(
            "SELECT {FIELDS} FROM precondition_checks WHERE caller_hash = ?1 AND caller_idx = ?2 AND key = ?3"
        ),
        params![&caller.hash.0[..], caller.idx, &key.0[..]],
        record_at,
    )
    .optional()
    .map_err(internal)
}

pub(crate) fn put_precondition(conn: &Connection, r: &PreconditionRecord) -> DbResult<()> {
    conn.execute(
        &format!(
            "INSERT OR REPLACE INTO precondition_checks ({FIELDS}) VALUES (?1, ?2, ?3, ?4, ?5, ?6)"
        ),
        params![
            &r.caller.hash.0[..],
            r.caller.idx,
            &r.key.0[..],
            r.solver,
            r.encoding,
            r.warnings
        ],
    )
    .map_err(internal)?;
    Ok(())
}

/// Every cached precondition check, oldest first.
pub(crate) fn all_preconditions(conn: &Connection) -> DbResult<Vec<PreconditionRecord>> {
    let mut stmt = conn
        .prepare(&format!(
            "SELECT {FIELDS} FROM precondition_checks ORDER BY rowid"
        ))
        .map_err(internal)?;
    stmt.query_map([], record_at)
        .and_then(|rows| rows.collect())
        .map_err(internal)
}

impl Codebase {
    /// The cached precondition checks of `caller` under `key`, if any.
    pub fn precondition_check(
        &self,
        caller: MemberRef,
        key: Hash,
    ) -> Result<Option<PreconditionRecord>, Diagnostic> {
        get_precondition(&self.conn, caller, key)
    }

    /// Records (or replaces) the precondition checks `r`.
    pub fn record_precondition_check(&mut self, r: &PreconditionRecord) -> Result<(), Diagnostic> {
        put_precondition(&self.conn, r)
    }
}
