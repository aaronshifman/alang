//! Typed holes in the store (TH1): which members hold holes, which reach one, and the todo
//! entries that keep both out of builds and checks until the holes are filled.
//!
//! A definition with holes is stored and bound like any other; the `holes` table marks its
//! member. Binding it puts its name in todo with `type.hole`, and binding a member that reaches
//! a marked one through `deps` (its recursive siblings included: `deps` holds a group's edges
//! between its own members) puts that name in todo with `type.hole_dependency`. Neither entry
//! means the source is stale, so export keeps both names (`is_hole_reason`).

use rusqlite::{Connection, OptionalExtension, params};

use crate::codebase::TodoItem;
use crate::db::{DbResult, Kind, MemberRef, clear_todo, internal, set_todo, todo_entry_reason};

pub(crate) const HOLE: &str = "type.hole";
pub(crate) const HOLE_DEPENDENCY: &str = "type.hole_dependency";

/// One hole as tools show it (TH1 spec §2 "The hole report"). Task 5 fills it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HoleInfo {
    /// `?acc` or `?2`.
    pub label: String,
    pub number: u32,
    pub name: Option<String>,
    pub paths: Vec<String>,
    /// Each occurrence's place in `view`'s source.
    pub spans: Vec<Span>,
    pub expected: String,
    pub effects: String,
    pub locals: Vec<(String, String)>,
    /// Fill texts, best first, names as `view` would print them.
    pub candidates: Vec<String>,
}

/// A hole occurrence's place in `view`'s source: a byte range, and its 1-based line and column.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub line: u32,
    pub column: u32,
}

/// Whether a todo reason is one of TH1's: current source, waiting for a fill.
pub(crate) fn is_hole_reason(reason: &str) -> bool {
    reason
        .strip_prefix(HOLE)
        .is_some_and(|rest| rest.starts_with(':') || rest.starts_with("_dependency:"))
}

/// Records that member `m` holds `count` hole occurrences (none: nothing is written).
pub(crate) fn record(conn: &Connection, m: MemberRef, count: u32) -> DbResult<()> {
    if count > 0 {
        conn.execute(
            "INSERT OR IGNORE INTO holes (hash, idx, count) VALUES (?1, ?2, ?3)",
            params![&m.hash.0[..], m.idx, count],
        )
        .map_err(internal)?;
    }
    Ok(())
}

/// The hole occurrence count of `m` itself.
pub(crate) fn count(conn: &Connection, m: MemberRef) -> DbResult<u32> {
    Ok(conn
        .query_row(
            "SELECT count FROM holes WHERE hash = ?1 AND idx = ?2",
            params![&m.hash.0[..], m.idx],
            |r| r.get(0),
        )
        .optional()
        .map_err(internal)?
        .unwrap_or(0))
}

/// Whether any member holds holes: the reachability query is skipped when none does.
fn any(conn: &Connection) -> DbResult<bool> {
    conn.query_row("SELECT EXISTS (SELECT 1 FROM holes)", [], |r| r.get(0))
        .map_err(internal)
}

/// The names of the members with holes that `m` reaches through `deps` (`m` itself included
/// when `inclusive`), sorted and each once. A member no current term name points at shows the
/// name it was defined under.
pub(crate) fn reached(conn: &Connection, m: MemberRef, inclusive: bool) -> DbResult<Vec<String>> {
    if !any(conn)? {
        return Ok(Vec::new());
    }
    let mut stmt = conn
        .prepare_cached(
            "WITH RECURSIVE reach(h, i) AS (
               SELECT ?1, ?2
               UNION
               SELECT d.to_hash, d.to_idx FROM deps d JOIN reach r
                 ON d.from_hash = r.h AND d.from_idx = r.i)
             SELECT DISTINCT COALESCE(n.name, m.display_name)
             FROM reach r
             JOIN holes ho ON ho.hash = r.h AND ho.idx = r.i
             JOIN members m ON m.hash = r.h AND m.idx = r.i
             LEFT JOIN names n ON n.kind = 'term' AND n.hash = r.h AND n.idx = r.i
             WHERE ?3 OR NOT (r.h = ?1 AND r.i = ?2)
             ORDER BY 1",
        )
        .map_err(internal)?;
    let rows = stmt
        .query_map(params![&m.hash.0[..], m.idx, inclusive], |r| r.get(0))
        .map_err(internal)?;
    rows.collect::<Result<_, _>>().map_err(internal)
}

/// After `name` (of `kind`) is bound to `m`, which already has its `deps`: the TH1 todo entry
/// it needs, if any. `summary` describes `m`'s own holes (`` `f` has 1 hole: ?1 : Int ``).
/// Binding cleared the name's todo entry already; a stale TH1 entry is cleared here anyway, so
/// this is right whenever it runs.
pub(crate) fn mark(
    conn: &Connection,
    kind: Kind,
    name: &str,
    m: MemberRef,
    summary: impl FnOnce() -> String,
) -> DbResult<()> {
    if count(conn, m)? > 0 {
        return set_todo(conn, kind, name, &format!("{HOLE}: {}", summary()));
    }
    if let Some(first) = reached(conn, m, false)?.first() {
        return set_todo(
            conn,
            kind,
            name,
            &format!("{HOLE_DEPENDENCY}: depends on a definition with holes (`{first}`)"),
        );
    }
    if todo_entry_reason(conn, kind, name)?
        .as_deref()
        .is_some_and(is_hole_reason)
    {
        clear_todo(conn, kind, name)?;
    }
    Ok(())
}

/// The TH1 todo entries among `names`, for a mutation's reply.
pub(crate) fn todo_items(conn: &Connection, names: &[(Kind, String)]) -> DbResult<Vec<TodoItem>> {
    let mut out = Vec::new();
    for (kind, name) in names {
        if let Some(reason) = todo_entry_reason(conn, *kind, name)?.filter(|r| is_hole_reason(r)) {
            out.push(TodoItem {
                kind: *kind,
                name: name.clone(),
                reason,
                holes: Vec::new(),
            });
        }
    }
    Ok(out)
}

/// `` `f` has 2 holes: ?1 : Int, ?acc : (List a) ``, from the checker's reports.
pub(crate) fn summary(name: &str, holes: &[alang_types::HoleReport]) -> String {
    let n = holes.len();
    let list: Vec<String> = holes
        .iter()
        .map(|h| format!("{} : {}", h.label(), h.expected))
        .collect();
    format!(
        "`{name}` has {n} hole{}: {}",
        if n == 1 { "" } else { "s" },
        list.join(", ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hole_reasons_are_recognized_by_their_codes() {
        assert!(is_hole_reason("type.hole: `f` has 1 hole: ?1 : Int"));
        assert!(is_hole_reason(
            "type.hole_dependency: depends on a definition with holes (`f`)"
        ));
        assert!(!is_hole_reason("type.holes_elsewhere: no"));
        assert!(!is_hole_reason("type.mismatch: expected Int"));
    }
}
