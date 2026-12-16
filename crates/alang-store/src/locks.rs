//! Locks: a human's approval of a spec property, a law or an assumption, at one member. Only the CLI locks and
//! unlocks. While a row is locked, no mutation may change its source, drop it or rename it. A
//! locked row whose current member differs from the approved one (a helper it uses changed) is
//! *drifted* until it is locked again.

use std::collections::BTreeSet;

use rusqlite::{Connection, OptionalExtension, params};

use alang_syntax::{AstPath, Diagnostic};

use crate::codebase::{Codebase, TodoItem};
use crate::db::{
    DbResult, Kind, MemberRef, dependencies, get_name, hash_of, in_todo, internal, member,
    name_source, names_pointing_to,
};
use crate::laws::{conformances_of, laws_of};
use crate::libs::refuse_read_only;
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
    /// `Spec` (a `target/prop` row), `Law` or `Assumption`.
    pub kind: Kind,
    pub name: String,
    /// The approved member.
    pub at: MemberRef,
    /// When it was locked or last re-approved, as `YYYY-MM-DDTHH:MM:SSZ`.
    pub locked_at: String,
    pub state: LockState,
    /// The approved source recorded with the lock.
    pub source: String,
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
    source: &str,
) -> DbResult<()> {
    conn.execute(
        "INSERT OR REPLACE INTO locks (kind, name, at_hash, at_idx, locked_at, source) VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
        params![kind.as_str(), name, &at.hash.0[..], at.idx, locked_at, source],
    )
    .map_err(internal)?;
    Ok(())
}

/// The source approved when the row was locked (kept in step with renames).
pub(crate) fn lock_source(conn: &Connection, kind: Kind, name: &str) -> DbResult<Option<String>> {
    conn.query_row(
        "SELECT source FROM locks WHERE kind = ?1 AND name = ?2",
        params![kind.as_str(), name],
        |r| r.get(0),
    )
    .optional()
    .map_err(internal)
}

pub(crate) fn set_lock_source(
    conn: &Connection,
    kind: Kind,
    name: &str,
    source: &str,
) -> DbResult<()> {
    conn.execute(
        "UPDATE locks SET source = ?3 WHERE kind = ?1 AND name = ?2",
        params![kind.as_str(), name, source],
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

/// Moves a lock with its row (a renamed definition carries its spec rows). A stale lock already
/// at the new name is dropped first, so it is neither inherited nor a key clash.
pub(crate) fn rename_lock(conn: &Connection, kind: Kind, old: &str, new: &str) -> DbResult<()> {
    delete_lock(conn, kind, new)?;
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
    for kind in [Kind::Spec, Kind::Law, Kind::Assumption] {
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
            let source = lock_source(conn, kind, &name)?.unwrap_or_default();
            out.push(Lock {
                kind,
                name,
                at,
                locked_at,
                state,
                source,
            });
        }
    }
    Ok(out)
}

/// The rows `name` denotes: a law, one spec property (`target/prop`), every law of the effect
/// `name` (V8), or every property of the spec for definition `name` and its conformance rows
/// (V8 `name/L`); then the assumption about `name`, if there is one.
fn rows_for(conn: &Connection, name: &str) -> DbResult<Vec<(Kind, String, MemberRef)>> {
    let mut out = if let Some(m) = get_name(conn, Kind::Law, name)? {
        vec![(Kind::Law, name.to_string(), m)]
    } else if let Some(m) = get_name(conn, Kind::Spec, name)? {
        vec![(Kind::Spec, name.to_string(), m)]
    } else if get_name(conn, Kind::Effect, name)?.is_some() {
        laws_of(conn, name)?
            .into_iter()
            .map(|(n, m, _)| (Kind::Law, n, m))
            .collect()
    } else {
        let specs = spec_rows(conn, name)?
            .into_iter()
            .map(|(n, m)| (Kind::Spec, n, m));
        let conforms = conformances_of(conn, name)?
            .into_iter()
            .map(|(n, m, _)| (Kind::Law, n, m));
        specs.chain(conforms).collect()
    };
    if let Some(m) = get_name(conn, Kind::Assumption, name)? {
        out.push((Kind::Assumption, name.to_string(), m));
    }
    Ok(out)
}

/// `store.not_found` for a name with nothing to lock: one bound to a data type or a
/// definition without a spec says so, rather than claiming nothing has that name.
fn nothing_to_lock(conn: &Connection, name: &str) -> Diagnostic {
    let exists = [Kind::Term, Kind::Data, Kind::Effect]
        .into_iter()
        .any(|k| get_name(conn, k, name).ok().flatten().is_some());
    if !exists {
        return crate::codebase::not_found(conn, name);
    }
    Diagnostic::new(
        "store.not_found",
        format!("`{name}` has no spec, law or assumption to lock"),
    )
    .at_path(&AstPath::root(name))
    .hint("only a definition's spec properties, laws, an effect's laws and (assume-total NAME) assumptions can be locked")
}

impl Codebase {
    /// Locks (or re-approves) the rows `name` denotes at their current members.
    pub fn lock(&mut self, name: &str) -> Result<Vec<Lock>, Diagnostic> {
        refuse_read_only(&self.conn, name)?;
        let rows = rows_for(&self.conn, name)?;
        if rows.is_empty() {
            return Err(nothing_to_lock(&self.conn, name));
        }
        let at = crate::notes::now();
        let tx = self.conn.savepoint().map_err(internal)?;
        let mut sources = Vec::new();
        for (kind, n, m) in &rows {
            let source = name_source(&tx, *kind, n)?
                .ok_or_else(|| internal(format!("`{n}` has no source to lock")))?;
            put_lock(&tx, *kind, n, *m, &at, &source)?;
            sources.push(source);
        }
        tx.commit().map_err(internal)?;
        Ok(rows
            .into_iter()
            .zip(sources)
            .map(|((kind, name, at_m), source)| Lock {
                kind,
                name,
                at: at_m,
                locked_at: at.clone(),
                state: LockState::Locked,
                source,
            })
            .collect())
    }

    /// Removes the locks on the rows `name` denotes; returns the rows that were locked.
    pub fn unlock(&mut self, name: &str) -> Result<Vec<String>, Diagnostic> {
        refuse_read_only(&self.conn, name)?;
        let mut targets: Vec<(Kind, String)> = rows_for(&self.conn, name)?
            .into_iter()
            .map(|(k, n, _)| (k, n))
            .collect();
        if targets.is_empty() {
            // The row may be gone while its lock remains (a drifted lock).
            targets = lock_rows_named(&self.conn, name)?;
        }
        if targets.is_empty() {
            return Err(nothing_to_lock(&self.conn, name));
        }
        let tx = self.conn.savepoint().map_err(internal)?;
        let mut out = Vec::new();
        for (kind, n) in targets {
            if delete_lock(&tx, kind, &n)? {
                out.push(n);
            }
        }
        tx.commit().map_err(internal)?;
        Ok(out)
    }

    /// Every lock: spec rows, then laws, then assumptions, each sorted by name.
    pub fn locks(&self) -> Result<Vec<Lock>, Diagnostic> {
        all_locks(&self.conn)
    }

    /// Restores an exported lock with its approved `source`. Its row must exist; the lock is
    /// drifted if the row now points elsewhere than `at`. Refused under a mount (plan D10).
    pub fn restore_lock(
        &mut self,
        kind: Kind,
        name: &str,
        at: MemberRef,
        locked_at: &str,
        source: &str,
    ) -> Result<(), Diagnostic> {
        refuse_read_only(&self.conn, name)?;
        if !kind.is_lockable() || get_name(&self.conn, kind, name)?.is_none() {
            return Err(Diagnostic::new(
                "import.unknown_lock",
                format!(
                    "`locks.txt` locks the {} `{name}`, which the tree does not define",
                    kind.as_str()
                ),
            )
            .hint("remove that line, or restore its spec, law or assumption file"));
        }
        put_lock(&self.conn, kind, name, at, locked_at, source)?;
        Ok(())
    }

    pub fn lock_state(&self, kind: Kind, name: &str) -> Result<Option<LockState>, Diagnostic> {
        match get_lock(&self.conn, kind, name)? {
            Some((at, _)) => Ok(Some(state_of(&self.conn, kind, name, at)?)),
            None => Ok(None),
        }
    }
}

/// `spec.locked` if replacing the rows `old` (current names and members) with rows named `kept`
/// would drop a locked row. This needs no type-checking, so it runs first.
pub(crate) fn refuse_locked_drops(
    conn: &Connection,
    kind: Kind,
    owner: &str,
    old: &[(String, MemberRef)],
    kept: &[String],
) -> DbResult<()> {
    let mut dropped = Vec::new();
    for (n, _) in old {
        if !kept.contains(n) && get_lock(conn, kind, n)?.is_some() {
            dropped.push(n.clone());
        }
    }
    if dropped.is_empty() {
        return Ok(());
    }
    Err(locked(
        kind,
        owner,
        &dropped,
        &format!("it would remove {}", quoted(&dropped)),
    ))
}

/// `spec.locked` if replacing the rows `old` (current names and members) with `new` (names and
/// members and sources) would change a locked row. Adding rows is always allowed; dropping is
/// `refuse_locked_drops`.
pub(crate) fn refuse_locked_changes(
    conn: &Connection,
    kind: Kind,
    owner: &str,
    old: &[(String, MemberRef)],
    new: &[(String, MemberRef, String)],
) -> DbResult<()> {
    let mut changed = Vec::new();
    for (n, m) in old {
        if get_lock(conn, kind, n)?.is_none() {
            continue;
        }
        if let Some((_, nm, src)) = new.iter().find(|(nn, _, _)| nn == n)
            && (nm != m || name_source(conn, kind, n)?.as_deref() != Some(src.as_str()))
        {
            changed.push(n.clone());
        }
    }
    if changed.is_empty() {
        return Ok(());
    }
    Err(locked(
        kind,
        owner,
        &changed,
        &format!("it would change {}", quoted(&changed)),
    ))
}

/// `spec.locked` for renaming a locked row.
pub(crate) fn refuse_locked_rename(conn: &Connection, kind: Kind, name: &str) -> DbResult<()> {
    if kind.is_lockable() && get_lock(conn, kind, name)?.is_some() {
        return Err(locked(
            kind,
            name,
            &[name.to_string()],
            &format!("`{name}` would be renamed"),
        ));
    }
    Ok(())
}

/// `spec.locked` for renaming or moving the definition `name` while a lock names it: a locked
/// spec row `name/…`, or a locked assumption that `name` is total. Likewise for the effect
/// `name` and its locked law rows `name/…`, and for a handler's locked conformance rows (V8).
/// The lock would follow the definition off `name`, which could then be defined again without
/// it (review R2).
pub(crate) fn refuse_locked_target_rename(conn: &Connection, name: &str) -> DbResult<()> {
    // Only rows that exist move; a drifted lock whose row is gone stays where it is.
    let mut rows = Vec::new();
    for (k, n, _) in rows_for(conn, name)? {
        if get_lock(conn, k, &n)?.is_none() {
            continue;
        }
        match k {
            // A spec property, or a law of the effect `name` or the handler `name`'s conformance
            // (V8).
            Kind::Spec => rows.push(n),
            Kind::Law if n != name => rows.push(n),
            Kind::Assumption => rows.push(format!("(assume-total {n})")),
            _ => {}
        }
    }
    if rows.is_empty() {
        return Ok(());
    }
    Err(Diagnostic::new(
        "spec.locked",
        format!(
            "`{name}` has locked properties ({}), and renaming it would move them off the name \
             they were locked under",
            quoted(&rows)
        ),
    )
    .at_path(&alang_syntax::AstPath::root(name))
    .hint(format!(
        "a lock holds a human's intent for the name `{name}`, and only `alang unlock` (CLI) \
         releases it: ask a human to unlock it first, or define the new name alongside `{name}` \
         and leave `{name}` in place"
    )))
}

/// How a diagnostic names the locked thing (its locked `rows`): a law is itself locked; a spec
/// has locked properties.
fn subject(kind: Kind, owner: &str, rows: &[String]) -> String {
    // An effect owns its law rows `EFFECT/LAW` (V8); a law's own name is never a type's.
    if kind == Kind::Law && !owner.contains('/') && alang_syntax::is_ctor_name(owner) {
        format!("the effect `{owner}` has locked laws")
    } else if kind == Kind::Law && rows.iter().any(|r| r != owner) {
        // A handler owns its conformance rows `HANDLER/LAW` (V8).
        format!("`{owner}` has locked conformance laws")
    } else if kind == Kind::Law {
        format!("the law `{owner}` is locked")
    } else if kind == Kind::Assumption {
        format!("the assumption that `{owner}` is total is locked")
    } else {
        format!("`{owner}` has locked properties")
    }
}

fn quoted(names: &[String]) -> String {
    names
        .iter()
        .map(|n| format!("`{n}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn locked(kind: Kind, owner: &str, rows: &[String], why: &str) -> Diagnostic {
    let hint = if kind == Kind::Assumption {
        "a locked assumption states a human's claim and only `alang unlock` (CLI) releases it; you may change the definition, or re-affirm the claim with (assume-total NAME)"
    } else {
        "locked properties state a human's intent and only `alang unlock` (CLI) releases them; you may add new properties or change the implementation"
    };
    Diagnostic::new(
        "spec.locked",
        format!("{}, and {why}", subject(kind, owner, rows)),
    )
    .at_path(&alang_syntax::AstPath::root(owner))
    .hint(hint)
}

/// The lock rows `name` denotes even when the row itself is gone: an exact law or spec-row
/// lock, or the spec-row and law locks `name/%`.
fn lock_rows_named(conn: &Connection, name: &str) -> DbResult<Vec<(Kind, String)>> {
    let mut out = Vec::new();
    for kind in [Kind::Law, Kind::Spec, Kind::Assumption] {
        if get_lock(conn, kind, name)?.is_some() {
            out.push((kind, name.to_string()));
        }
    }
    let mut stmt = conn
        .prepare(
            "SELECT name FROM locks WHERE kind = ?1 AND substr(name, 1, ?2) = ?3 ORDER BY name",
        )
        .map_err(internal)?;
    let prefix = format!("{name}/");
    // Spec rows `target/prop`, and (V8) an effect's laws or a handler's conformance rows.
    for kind in [Kind::Spec, Kind::Law] {
        let rows: Vec<String> = stmt
            .query_map(
                params![kind.as_str(), prefix.chars().count() as i64, prefix],
                |r| r.get(0),
            )
            .map_err(internal)?
            .collect::<Result<_, _>>()
            .map_err(internal)?;
        out.extend(rows.into_iter().map(|n| (kind, n)));
    }
    Ok(out)
}

/// What `view` shows about a locked row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockView {
    pub state: LockState,
    /// The source recorded in the lock row (`locks.source`) when it was locked or re-approved,
    /// kept in step with renames; `None` when the row recorded none.
    pub approved_source: Option<String>,
    /// The display names of the dependencies that differ between the approved and the current
    /// member, sorted.
    pub moved_helpers: Vec<String>,
    /// True when the approved member is not in this codebase (an imported drifted lock), so
    /// which helpers moved cannot be known and `moved_helpers` is empty.
    pub helpers_unknown: bool,
}

/// Whether `name` occurs in `source` as a whole symbol.
fn mentions(source: &str, name: &str) -> bool {
    let delim = |c: char| c.is_whitespace() || c == '(' || c == ')';
    source.match_indices(name).any(|(i, _)| {
        source[..i].chars().next_back().is_none_or(delim)
            && source[i + name.len()..].chars().next().is_none_or(delim)
    })
}

/// The current names of the members in `ms`: every Term/Data/Effect name bound to the member (only
/// those `source` mentions when there are several), or its first-stored display name when it has
/// no current name.
fn current_names(
    conn: &Connection,
    ms: &BTreeSet<MemberRef>,
    source: &str,
) -> DbResult<BTreeSet<String>> {
    let mut out = BTreeSet::new();
    for m in ms {
        let mut bound = Vec::new();
        for kind in [Kind::Term, Kind::Data, Kind::Effect] {
            for (n, r) in names_pointing_to(conn, kind, &m.hash)? {
                if r == *m {
                    bound.push(n);
                }
            }
        }
        if bound.len() > 1 {
            let mentioned: Vec<String> = bound
                .iter()
                .filter(|n| mentions(source, n))
                .cloned()
                .collect();
            if !mentioned.is_empty() {
                bound = mentioned;
            }
        }
        if bound.is_empty() {
            if let Some(row) = member(conn, *m)? {
                out.insert(row.display_name);
            }
        } else {
            out.extend(bound);
        }
    }
    Ok(out)
}

pub(crate) fn drift_todos(conn: &Connection) -> DbResult<Vec<TodoItem>> {
    let mut out = Vec::new();
    for l in all_locks(conn)? {
        if l.state != LockState::Drifted || in_todo(conn, l.kind, &l.name)? {
            continue;
        }
        let why = if get_name(conn, l.kind, &l.name)?.is_none() {
            "its row is gone"
        } else {
            "a helper it uses moved"
        };
        out.push(TodoItem {
            kind: l.kind,
            name: l.name.clone(),
            reason: format!(
                "spec.locked_drift: `{}` changed since it was locked ({why}); a human re-approves it with `alang lock {}`",
                l.name, l.name
            ),
            holes: Vec::new(),
            fix: None,
        });
    }
    Ok(out)
}

impl Codebase {
    /// The lock on `(kind, name)` as `view` shows it, or `None` if it is not locked.
    pub fn lock_view(&self, kind: Kind, name: &str) -> Result<Option<LockView>, Diagnostic> {
        let Some((at, _)) = get_lock(&self.conn, kind, name)? else {
            return Ok(None);
        };
        let state = state_of(&self.conn, kind, name, at)?;
        let approved_source = lock_source(&self.conn, kind, name)?;
        let mut moved_helpers = Vec::new();
        let helpers_unknown = member(&self.conn, at)?.is_none();
        if !helpers_unknown
            && let Some(now) = get_name(&self.conn, kind, name)?
            && now != at
        {
            let before: BTreeSet<MemberRef> = dependencies(&self.conn, at)?.into_iter().collect();
            let after: BTreeSet<MemberRef> = dependencies(&self.conn, now)?.into_iter().collect();
            let new_deps: BTreeSet<MemberRef> = after.difference(&before).copied().collect();
            let source = name_source(&self.conn, kind, name)?.unwrap_or_default();
            moved_helpers = current_names(&self.conn, &new_deps, &source)?
                .into_iter()
                .collect();
        }
        Ok(Some(LockView {
            state,
            approved_source,
            moved_helpers,
            helpers_unknown,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unlock_removes_a_lock_whose_row_is_gone() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define(
            "(def id (fn (xs) xs))
(spec id : (forall (a) (-> a a)) (prop same (fn (x) (eq (id x) x))))
(law l (fn (x) (eq x x)))",
        )
        .unwrap();
        c.lock("l").unwrap();
        c.lock("id").unwrap();
        crate::db::set_name(&c.conn, Kind::Law, "l", None, "test").unwrap();
        crate::db::set_name(&c.conn, Kind::Spec, "id/same", None, "test").unwrap();
        assert_eq!(c.unlock("l").unwrap(), ["l"]);
        assert_eq!(c.unlock("id").unwrap(), ["id/same"]);
        assert!(c.locks().unwrap().is_empty());
        assert_eq!(c.unlock("l").unwrap_err().code, "store.not_found");
    }

    #[test]
    fn rename_lock_replaces_a_stale_lock_at_the_new_name() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define(
            "(def f (fn (x) x))\n(spec f : (forall (a) (-> a a)) (prop p (fn (x) (eq (f x) x))))",
        )
        .unwrap();
        c.lock("f").unwrap();
        let at = get_lock(&c.conn, Kind::Spec, "f/p").unwrap().unwrap().0;
        put_lock(&c.conn, Kind::Spec, "g/p", at, "stale", "stale src").unwrap();
        rename_lock(&c.conn, Kind::Spec, "f/p", "g/p").unwrap();
        assert!(get_lock(&c.conn, Kind::Spec, "f/p").unwrap().is_none());
        assert_ne!(
            get_lock(&c.conn, Kind::Spec, "g/p").unwrap().unwrap().1,
            "stale"
        );
    }
}
