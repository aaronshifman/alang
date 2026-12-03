//! V8: effect laws and conformance rows (spec §2, §3). Both are `Kind::Law` rows told apart by
//! their group's tag: an effect law `EFFECT/LAW` (never run on its own) and a conformance
//! `HANDLER/LAW` (an ordinary law, elaborated from the effect law).
//!
//! An effect's laws are never part of its hash (AM2): the effect is stored with its operations
//! only, and `view` and export put its law rows back into its form (`effect_with_laws`).

use std::collections::HashSet;

use alang_syntax::{ConformsDecl, EffectLawDecl, Form, TopLevel};
use rusqlite::{Connection, params};

use crate::codebase::stored_form;
use crate::db::{DbResult, Kind, MemberRef, internal, named};
use crate::props::stored_prop_form;

pub(crate) const EFFECT_LAW_TAG: &[u8] = b"alang-effect-law\0";
pub(crate) const CONFORMS_TAG: &[u8] = b"alang-conforms\0";

/// The names of every current effect-law row: one query, like `requires_rows`.
pub(crate) fn effect_law_rows(conn: &Connection) -> DbResult<HashSet<String>> {
    let mut stmt = conn
        .prepare_cached(
            "SELECT n.name FROM names n JOIN groups g ON g.hash = n.hash \
             WHERE n.kind = ?1 AND substr(g.bytes, 1, ?2) = ?3",
        )
        .map_err(internal)?;
    let rows = stmt
        .query_map(
            params![
                Kind::Law.as_str(),
                EFFECT_LAW_TAG.len() as i64,
                EFFECT_LAW_TAG
            ],
            |r| r.get::<_, String>(0),
        )
        .map_err(internal)?;
    rows.collect::<Result<_, _>>().map_err(internal)
}

/// The current law rows of `effect` (`EFFECT/…`), in name order, with their stored forms: one
/// range query over the names' key (`/` sorts just before `0`) joined with the tag check.
pub(crate) fn laws_of(
    conn: &Connection,
    effect: &str,
) -> DbResult<Vec<(String, MemberRef, EffectLawDecl)>> {
    let rows = named(
        conn,
        "SELECT n.name, n.hash, n.idx FROM names n JOIN groups g ON g.hash = n.hash \
         WHERE n.kind = ?1 AND n.name >= ?2 AND n.name < ?3 \
         AND substr(g.bytes, 1, ?4) = ?5 ORDER BY n.name",
        params![
            Kind::Law.as_str(),
            format!("{effect}/"),
            format!("{effect}0"),
            EFFECT_LAW_TAG.len() as i64,
            EFFECT_LAW_TAG
        ],
    )?;
    let mut out = Vec::new();
    for (n, m) in rows {
        let Form::EffectLaw(d) = stored_prop_form(conn, Kind::Law, &n)? else {
            return Err(internal(format!("effect law `{n}` holds no effect law")));
        };
        out.push((n, m, d));
    }
    Ok(out)
}

/// The stored effect `name` with its law rows put back, in name order: how `view` and export
/// show it.
pub(crate) fn effect_with_laws(conn: &Connection, name: &str) -> DbResult<TopLevel> {
    let mut form = stored_form(conn, Kind::Effect, name)?;
    if let TopLevel::Effect(e) = &mut form {
        e.laws = laws_of(conn, name)?
            .into_iter()
            .map(|(_, _, d)| d.law)
            .collect();
    }
    Ok(form)
}

/// Every current conformance row, `(name, member, form)`, in name order: one query, like
/// `effect_law_rows`. Each stored form names its law (`(conforms H E L)`).
pub(crate) fn conformance_rows(
    conn: &Connection,
) -> DbResult<Vec<(String, MemberRef, ConformsDecl)>> {
    let rows = named(
        conn,
        "SELECT n.name, n.hash, n.idx FROM names n JOIN groups g ON g.hash = n.hash \
         WHERE n.kind = ?1 AND substr(g.bytes, 1, ?2) = ?3 ORDER BY n.name",
        params![Kind::Law.as_str(), CONFORMS_TAG.len() as i64, CONFORMS_TAG],
    )?;
    conformance_forms(conn, rows)
}

/// The current conformance rows of `handler` (`HANDLER/…`), in name order: a range query, as
/// `laws_of` makes.
pub(crate) fn conformances_of(
    conn: &Connection,
    handler: &str,
) -> DbResult<Vec<(String, MemberRef, ConformsDecl)>> {
    let rows = named(
        conn,
        "SELECT n.name, n.hash, n.idx FROM names n JOIN groups g ON g.hash = n.hash \
         WHERE n.kind = ?1 AND n.name >= ?2 AND n.name < ?3 \
         AND substr(g.bytes, 1, ?4) = ?5 ORDER BY n.name",
        params![
            Kind::Law.as_str(),
            format!("{handler}/"),
            format!("{handler}0"),
            CONFORMS_TAG.len() as i64,
            CONFORMS_TAG
        ],
    )?;
    // A handler whose own name has a `/` (`h/x`) has rows in the range too.
    let mut out = conformance_forms(conn, rows)?;
    out.retain(|(_, _, c)| c.handler == handler);
    Ok(out)
}

/// The stored forms of the conformance rows `rows`.
fn conformance_forms(
    conn: &Connection,
    rows: Vec<(String, MemberRef)>,
) -> DbResult<Vec<(String, MemberRef, ConformsDecl)>> {
    let mut out = Vec::new();
    for (n, m) in rows {
        let Form::Conforms(c) = stored_prop_form(conn, Kind::Law, &n)? else {
            return Err(internal(format!("conformance `{n}` holds no conforms")));
        };
        out.push((n, m, c));
    }
    Ok(out)
}

/// Every pending conformance row (`pending_conforms`), `(row, effect)`, in name order: one whose
/// row was never bound, so it has only a todo entry.
pub(crate) fn pending_conformances(conn: &Connection) -> DbResult<Vec<(String, String)>> {
    let mut stmt = conn
        .prepare_cached("SELECT row, effect FROM pending_conforms ORDER BY row")
        .map_err(internal)?;
    let rows = stmt
        .query_map([], |r| Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?)))
        .map_err(internal)?;
    rows.collect::<Result<_, _>>().map_err(internal)
}

/// Records `row` as pending its conformance to `effect`.
pub(crate) fn set_pending(conn: &Connection, row: &str, effect: &str) -> DbResult<()> {
    conn.execute(
        "INSERT OR REPLACE INTO pending_conforms (row, effect) VALUES (?1, ?2)",
        params![row, effect],
    )
    .map_err(internal)?;
    Ok(())
}

/// Forgets that `row` is pending (it was bound, or its law is gone).
pub(crate) fn clear_pending(conn: &Connection, row: &str) -> DbResult<()> {
    conn.execute("DELETE FROM pending_conforms WHERE row = ?1", params![row])
        .map_err(internal)?;
    Ok(())
}

/// Moves the pending row `old` to `new` (its handler was renamed).
pub(crate) fn rename_pending(conn: &Connection, old: &str, new: &str) -> DbResult<()> {
    conn.execute(
        "UPDATE pending_conforms SET row = ?2 WHERE row = ?1",
        params![old, new],
    )
    .map_err(internal)?;
    Ok(())
}

/// Points the pending rows of effect `old` at `new` (the effect was renamed).
pub(crate) fn rename_pending_effect(conn: &Connection, old: &str, new: &str) -> DbResult<()> {
    conn.execute(
        "UPDATE pending_conforms SET effect = ?2 WHERE effect = ?1",
        params![old, new],
    )
    .map_err(internal)?;
    Ok(())
}
