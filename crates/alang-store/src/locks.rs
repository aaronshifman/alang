//! Locks: a human's approval of a spec property or a law, at one member. Only the CLI locks and
//! unlocks. While a row is locked, no mutation may change its source, drop it or rename it. A
//! locked row whose current member differs from the approved one (a helper it uses changed) is
//! *drifted* until it is locked again.

use rusqlite::{Connection, OptionalExtension, params};

use alang_syntax::Diagnostic;

use crate::codebase::Codebase;
use crate::db::{DbResult, Kind, MemberRef, get_name, hash_of, internal};
use crate::props::spec_rows;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LockState {
    /// The row still points at the approved member.
    Locked,
    /// It has moved since it was approved.
    Drifted,
}

impl LockState {
    pub fn as_str(self) -> &'static str {
        match self {
            LockState::Locked => "locked",
            LockState::Drifted => "drifted",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lock {
    /// `Spec` (a `target/prop` row) or `Law`.
    pub kind: Kind,
    pub name: String,
    /// The approved member.
    pub at: MemberRef,
    /// When it was locked or last re-approved, as `YYYY-MM-DDTHH:MM:SSZ`.
    pub locked_at: String,
    pub state: LockState,
}

pub(crate) fn get_lock(
    conn: &Connection,
    kind: Kind,
    name: &str,
) -> DbResult<Option<(MemberRef, String)>> {
    let row = conn
        .query_row(
            "SELECT at_hash, at_idx, locked_at FROM locks WHERE kind = ?1 AND name = ?2",
            params![kind.as_str(), name],
            |r| {
                Ok((
                    r.get::<_, Vec<u8>>(0)?,
                    r.get::<_, u32>(1)?,
                    r.get::<_, String>(2)?,
                ))
            },
        )
        .optional()
        .map_err(internal)?;
    row.map(|(h, idx, at)| {
        Ok((
            MemberRef {
                hash: hash_of(h)?,
                idx,
            },
            at,
        ))
    })
    .transpose()
}

pub(crate) fn put_lock(
    conn: &Connection,
    kind: Kind,
    name: &str,
    at: MemberRef,
    locked_at: &str,
) -> DbResult<()> {
    conn.execute(
        "INSERT OR REPLACE INTO locks (kind, name, at_hash, at_idx, locked_at) VALUES (?1, ?2, ?3, ?4, ?5)",
        params![kind.as_str(), name, &at.hash.0[..], at.idx, locked_at],
    )
    .map_err(internal)?;
    Ok(())
}

fn delete_lock(conn: &Connection, kind: Kind, name: &str) -> DbResult<bool> {
    let n = conn
        .execute(
            "DELETE FROM locks WHERE kind = ?1 AND name = ?2",
            params![kind.as_str(), name],
        )
        .map_err(internal)?;
    Ok(n > 0)
}

/// Moves a lock with its row (a renamed definition carries its spec rows).
#[allow(dead_code)] // wired into rename by a later task
pub(crate) fn rename_lock(conn: &Connection, kind: Kind, old: &str, new: &str) -> DbResult<()> {
    conn.execute(
        "UPDATE locks SET name = ?3 WHERE kind = ?1 AND name = ?2",
        params![kind.as_str(), old, new],
    )
    .map_err(internal)?;
    Ok(())
}

/// The state of a lock approved at `at`: drifted when the row now points elsewhere (or is gone).
pub(crate) fn state_of(
    conn: &Connection,
    kind: Kind,
    name: &str,
    at: MemberRef,
) -> DbResult<LockState> {
    Ok(if get_name(conn, kind, name)? == Some(at) {
        LockState::Locked
    } else {
        LockState::Drifted
    })
}

pub(crate) fn all_locks(conn: &Connection) -> DbResult<Vec<Lock>> {
    let mut out = Vec::new();
    for kind in [Kind::Spec, Kind::Law] {
        let mut stmt = conn
            .prepare("SELECT name FROM locks WHERE kind = ?1 ORDER BY name")
            .map_err(internal)?;
        let rows: Vec<String> = stmt
            .query_map(params![kind.as_str()], |r| r.get(0))
            .map_err(internal)?
            .collect::<Result<_, _>>()
            .map_err(internal)?;
        for name in rows {
            let (at, locked_at) = get_lock(conn, kind, &name)?
                .ok_or_else(|| internal("a lock vanished while being listed"))?;
            let state = state_of(conn, kind, &name, at)?;
            out.push(Lock {
                kind,
                name,
                at,
                locked_at,
                state,
            });
        }
    }
    Ok(out)
}

/// The rows `name` denotes: a law, one spec property (`target/prop`), or every property of the
/// spec for definition `name`.
fn rows_for(conn: &Connection, name: &str) -> DbResult<Vec<(Kind, String, MemberRef)>> {
    if let Some(m) = get_name(conn, Kind::Law, name)? {
        return Ok(vec![(Kind::Law, name.to_string(), m)]);
    }
    if let Some(m) = get_name(conn, Kind::Spec, name)? {
        return Ok(vec![(Kind::Spec, name.to_string(), m)]);
    }
    Ok(spec_rows(conn, name)?
        .into_iter()
        .map(|(n, m)| (Kind::Spec, n, m))
        .collect())
}

fn nothing_to_lock(conn: &Connection, name: &str) -> Diagnostic {
    let mut d = crate::codebase::not_found(conn, name);
    if get_name(conn, Kind::Term, name).ok().flatten().is_some() {
        d = d.hint(format!(
            "`{name}` is a definition without a spec; only specs and laws can be locked"
        ));
    }
    d
}

impl Codebase {
    /// Locks (or re-approves) the rows `name` denotes at their current members.
    pub fn lock(&mut self, name: &str) -> Result<Vec<Lock>, Diagnostic> {
        let rows = rows_for(&self.conn, name)?;
        if rows.is_empty() {
            return Err(nothing_to_lock(&self.conn, name));
        }
        let at = crate::notes::now();
        let tx = self.conn.savepoint().map_err(internal)?;
        for (kind, n, m) in &rows {
            put_lock(&tx, *kind, n, *m, &at)?;
        }
        tx.commit().map_err(internal)?;
        Ok(rows
            .into_iter()
            .map(|(kind, name, at_m)| Lock {
                kind,
                name,
                at: at_m,
                locked_at: at.clone(),
                state: LockState::Locked,
            })
            .collect())
    }

    /// Removes the locks on the rows `name` denotes; returns the rows that were locked.
    pub fn unlock(&mut self, name: &str) -> Result<Vec<String>, Diagnostic> {
        let rows = rows_for(&self.conn, name)?;
        if rows.is_empty() {
            return Err(nothing_to_lock(&self.conn, name));
        }
        let mut out = Vec::new();
        for (kind, n, _) in rows {
            if delete_lock(&self.conn, kind, &n)? {
                out.push(n);
            }
        }
        Ok(out)
    }

    /// Every lock: spec rows, then laws, each sorted by name.
    pub fn locks(&self) -> Result<Vec<Lock>, Diagnostic> {
        all_locks(&self.conn)
    }

    pub fn lock_state(&self, kind: Kind, name: &str) -> Result<Option<LockState>, Diagnostic> {
        match get_lock(&self.conn, kind, name)? {
            Some((at, _)) => Ok(Some(state_of(&self.conn, kind, name, at)?)),
            None => Ok(None),
        }
    }
}
