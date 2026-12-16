//! Typed holes in the store (TH1): which members hold holes, which reach one, and the todo
//! entries that keep both out of builds and checks until the holes are filled.
//!
//! A definition with holes is stored and bound like any other. The `holes` table has a row for
//! every member that holds holes or reaches one through `deps`, with its own occurrence count
//! (0 when it only reaches them). Members are immutable, so the row is computed once, at
//! `store` time, from the member's own holes, its direct dependencies' rows and its group's
//! (recursive siblings reach each other). A member with no row reaches none.
//!
//! Binding a term with holes puts its name in todo with `type.hole`; binding a term, law or spec
//! row that reaches one puts it in todo with `type.hole_dependency`. Neither entry means the
//! source is stale, so export keeps both names (`is_hole_reason`).
//!
//! A data type names its via functions rather than depending on them, so a row never follows
//! one: a type whose via function holds holes gets no row, and neither do its users through it.
//! So `cached` and `ls` show a property whose holes are only reachable through a via function
//! as plain "unchecked", not as waiting on holes.
//! `build` also asks of every member it lowered whether it holds holes (`holed_labelled`).

use std::collections::HashMap;

use alang_syntax::{Form, TopLevel, parse_program};
use alang_types::{CandidateHead, HoleReport};
use rusqlite::{Connection, OptionalExtension, params};

use crate::codebase::{TodoItem, prepare, stored_form};
use crate::db::{
    DbResult, Kind, MemberRef, get_name, internal, member, member_at, set_todo, todo_entry_reason,
    todos,
};
use crate::resolve::{Resolver, Scope, display_source_in, resolver_in};

pub(crate) const HOLE: &str = "type.hole";
pub(crate) const HOLE_DEPENDENCY: &str = "type.hole_dependency";

/// One hole as tools show it (TH1 spec §2 "The hole report"): the checker's report, with every
/// name as `view` prints it and each occurrence's place in `view`'s source.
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

/// A current term's source as `view` shows it, and the namespace that text is written in.
pub(crate) struct Shown<'a> {
    pub text: &'a str,
    pub ns: &'a str,
}

/// The reports of the current term `name`'s own holes, in number order, for `view`: `form` is
/// its stored form and `shown` its source. Empty when its member holds none.
///
/// Reports are not stored: the stored form is re-checked as propagation checks it. A form that
/// no longer checks (in todo for another reason, against newer definitions) gets none.
pub(crate) fn view_infos(
    conn: &Connection,
    scope: &Scope,
    name: &str,
    form: &TopLevel,
    shown: Shown<'_>,
) -> DbResult<Vec<HoleInfo>> {
    let Some(m) = holed_member(conn, name)? else {
        return Ok(Vec::new());
    };
    let mut reports = reports(conn, vec![form.clone()]);
    let mut reports = reports.remove(name).unwrap_or_default();
    drop_cycles(conn, name, m, &mut reports)?;
    Ok(render(scope, form, shown, &reports))
}

/// `view_infos` for each of `names` (terms with a `type.hole` todo entry). It never fails: a
/// name whose form can't be read or shown gets no reports, and its todo entry still says what
/// waits.
///
/// The forms are checked as one batch where that gives the reports `view` gives, one check
/// each otherwise. In a batch the checker takes the members' references to each other as
/// references within the batch: their schemes are inferred together (monomorphic within a
/// recursive group) and their `assume-total` claims are dropped, so a form that uses another
/// of them is checked alone, against that one's stored scheme, as `view` checks it. Direct
/// references are enough: a form reaching another only through a stored definition sees that
/// definition's stored scheme either way.
pub(crate) fn todo_infos(
    conn: &Connection,
    scope: &Scope,
    names: &[String],
) -> HashMap<String, Vec<HoleInfo>> {
    let mut shown = Vec::new();
    for name in names {
        if let Ok(Some(m)) = holed_member(conn, name)
            && let Ok(form) = stored_form(conn, Kind::Term, name)
        {
            let (text, ns) = display_source_in(scope, name, &Form::Top(form.clone()));
            shown.push((name, m, form, text, ns));
        }
    }
    let members: Vec<MemberRef> = shown.iter().map(|(_, m, ..)| *m).collect();
    let (mut batch, mut alone) = (Vec::new(), Vec::new());
    for (_, m, form, ..) in &shown {
        let uses_another = members
            .iter()
            .any(|o| o != m && uses(conn, *m, *o).unwrap_or(true));
        if uses_another {
            alone.push(form.clone());
        } else {
            batch.push(form.clone());
        }
    }
    let mut reports = reports(conn, batch);
    for form in alone {
        reports.extend(self::reports(conn, vec![form]));
    }
    shown
        .iter()
        .map(|(name, m, form, text, ns)| {
            let mut r = reports.remove(*name).unwrap_or_default();
            if drop_cycles(conn, name, *m, &mut r).is_err() {
                r.clear();
            }
            let infos = render(scope, form, Shown { text, ns }, &r);
            ((*name).clone(), infos)
        })
        .collect()
}

/// The member of the current term `name`, if it holds holes itself.
fn holed_member(conn: &Connection, name: &str) -> DbResult<Option<MemberRef>> {
    Ok(match get_name(conn, Kind::Term, name)? {
        Some(m) if row(conn, m)?.is_some_and(|own| own > 0) => Some(m),
        _ => None,
    })
}

/// Whether `from` refers to `to` directly.
fn uses(conn: &Connection, from: MemberRef, to: MemberRef) -> DbResult<bool> {
    conn.query_row(
        "SELECT 1 FROM deps
         WHERE from_hash = ?1 AND from_idx = ?2 AND to_hash = ?3 AND to_idx = ?4",
        params![&from.hash.0[..], from.idx, &to.hash.0[..], to.idx],
        |_| Ok(()),
    )
    .optional()
    .map(|r| r.is_some())
    .map_err(internal)
}

/// Whether `from` reaches `to` through `deps`. `to` holds holes, so every member on the way
/// has a `holes` row: the walk keeps to those.
fn reaches(conn: &Connection, from: MemberRef, to: MemberRef) -> DbResult<bool> {
    if row(conn, from)?.is_none() {
        return Ok(false);
    }
    conn.query_row(
        "WITH RECURSIVE reach(h, i) AS (
           SELECT ?1, ?2
           UNION
           SELECT d.to_hash, d.to_idx FROM deps d
             JOIN reach r ON d.from_hash = r.h AND d.from_idx = r.i
             JOIN holes x ON x.hash = d.to_hash AND x.idx = d.to_idx)
         SELECT 1 FROM reach WHERE h = ?3 AND i = ?4 LIMIT 1",
        params![&from.hash.0[..], from.idx, &to.hash.0[..], to.idx],
        |_| Ok(()),
    )
    .optional()
    .map(|r| r.is_some())
    .map_err(internal)
}

/// Drops the candidates of `name`'s (member `m`) holes whose head is a stored definition that
/// reaches `m`: filling one in would close a recursion the checker can't see, since it knows a
/// stored definition only by its scheme. Such a fill may still check (under `div`), so this is
/// conservative. `name` itself stays: the checker knows its own recursion.
fn drop_cycles(
    conn: &Connection,
    name: &str,
    m: MemberRef,
    reports: &mut [HoleReport],
) -> DbResult<()> {
    let mut known: HashMap<String, bool> = HashMap::new();
    for r in reports.iter_mut() {
        let mut keep = Vec::new();
        for c in r.candidates.drain(..) {
            let cycle = match &c.head {
                CandidateHead::Global(g) if g != name => match known.get(g) {
                    Some(b) => *b,
                    None => {
                        let b = match get_name(conn, Kind::Term, g)? {
                            Some(h) => reaches(conn, h, m)?,
                            None => false,
                        };
                        known.insert(g.clone(), b);
                        b
                    }
                },
                _ => false,
            };
            if !cycle {
                keep.push(c);
            }
        }
        r.candidates = keep;
    }
    Ok(())
}

/// The checker's reports for each of `forms` (stored term forms) by name: checked together, as
/// one batch, or one at a time when they don't check together. A form that doesn't check on its
/// own gets none.
fn reports(conn: &Connection, forms: Vec<TopLevel>) -> HashMap<String, Vec<HoleReport>> {
    let names: Vec<String> = forms.iter().map(|f| f.name().to_string()).collect();
    match prepare(conn, forms.clone()) {
        Ok(p) => p
            .checked
            .defs
            .into_iter()
            .filter(|d| names.contains(&d.name))
            .map(|d| (d.name, d.holes))
            .collect(),
        Err(_) if forms.len() > 1 => forms
            .into_iter()
            .flat_map(|f| reports(conn, vec![f]))
            .collect(),
        Err(_) => HashMap::new(),
    }
}

/// `reports` of `form`'s holes as tools show them, with spans in `shown`'s text.
fn render(
    scope: &Scope,
    form: &TopLevel,
    shown: Shown<'_>,
    reports: &[HoleReport],
) -> Vec<HoleInfo> {
    let TopLevel::Def(def) = form else {
        return Vec::new();
    };
    // Every occurrence in pre-order, which is the text order of `view`'s source (TH1 D1): the
    // k-th span is occurrence k. A `(namespace …)` header holds no holes.
    let occurrences: Vec<Option<&str>> = alang_syntax::holes_in(&def.body)
        .into_iter()
        .map(|h| h.name.as_deref())
        .collect();
    let spans = alang_syntax::hole_spans(shown.text).unwrap_or_default();
    // Should the two ever disagree, no spans beat wrong ones.
    let aligned = spans.len() == occurrences.len();
    debug_assert!(aligned, "spans and holes disagree in {}", shown.text);
    let short = resolver_in(scope, shown.ns);
    reports
        .iter()
        .map(|r| {
            let at: Vec<usize> = match &r.name {
                Some(n) => (0..occurrences.len())
                    .filter(|&k| occurrences[k] == Some(n.as_str()))
                    .collect(),
                None => vec![r.index as usize - 1],
            };
            let spans = if aligned {
                at.iter()
                    .map(|&k| {
                        let s = &spans[k];
                        Span {
                            start: s.start,
                            end: s.end,
                            line: s.line,
                            column: s.column,
                        }
                    })
                    .collect()
            } else {
                Vec::new()
            };
            info(&short, r, spans)
        })
        .collect()
}

/// `r` as tools show it, with names written for `short`.
fn info(short: &Resolver<'_>, r: &HoleReport, spans: Vec<Span>) -> HoleInfo {
    let locals: Vec<String> = r.locals.iter().map(|(n, _)| n.clone()).collect();
    let candidates = r
        .candidates
        .iter()
        .map(|c| {
            let head = match &c.head {
                CandidateHead::Local(n) | CandidateHead::Builtin(n) => n.clone(),
                CandidateHead::Global(full) => short.short_term(full, &locals),
            };
            if c.args.is_empty() {
                head
            } else {
                format!("({head} {})", c.args.join(" "))
            }
        })
        .collect();
    HoleInfo {
        label: r.label(),
        number: r.index,
        name: r.name.clone(),
        paths: r.paths.clone(),
        spans,
        expected: short.short_type_text(&r.expected),
        effects: short.short_row_text(&r.effects),
        locals: r
            .locals
            .iter()
            .map(|(n, t)| (n.clone(), short.short_type_text(t)))
            .collect(),
        candidates,
    }
}

/// Whether a todo reason is one of TH1's: current source, waiting for a fill.
pub(crate) fn is_hole_reason(reason: &str) -> bool {
    reason
        .split_once(':')
        .is_some_and(|(code, _)| code == HOLE || code == HOLE_DEPENDENCY)
}

/// Whether a todo reason is a definition's own `type.hole` one, which lists its holes.
pub(crate) fn is_own_hole_reason(reason: &str) -> bool {
    reason.split_once(':').is_some_and(|(code, _)| code == HOLE)
}

/// `m`'s row: its own hole occurrence count, if it holds or reaches holes.
fn row(conn: &Connection, m: MemberRef) -> DbResult<Option<u32>> {
    conn.query_row(
        "SELECT count FROM holes WHERE hash = ?1 AND idx = ?2",
        params![&m.hash.0[..], m.idx],
        |r| r.get(0),
    )
    .optional()
    .map_err(internal)
}

/// Whether `m` holds or reaches holes: whether it has a row.
pub(crate) fn reaches_any(conn: &Connection, m: MemberRef) -> DbResult<bool> {
    Ok(row(conn, m)?.is_some())
}

/// Records the rows of one group's members, given as (member, own hole count, dependencies):
/// every member reaches holes when any of them holds some or depends on a member that reaches
/// some. The dependencies' rows must be stored already (groups are stored in dependency order).
/// Rewriting a stored group's rows writes the same rows.
pub(crate) fn record_group<'a>(
    conn: &Connection,
    members: impl IntoIterator<Item = (MemberRef, u32, &'a [MemberRef])>,
) -> DbResult<()> {
    let members: Vec<(MemberRef, u32, &[MemberRef])> = members.into_iter().collect();
    let mut reaches = members.iter().any(|(_, own, _)| *own > 0);
    for (m, _, deps) in &members {
        if reaches {
            break;
        }
        for d in deps.iter().filter(|d| d.hash != m.hash) {
            if row(conn, *d)?.is_some() {
                reaches = true;
                break;
            }
        }
    }
    if reaches {
        for (m, own, _) in &members {
            conn.execute(
                "INSERT OR IGNORE INTO holes (hash, idx, count) VALUES (?1, ?2, ?3)",
                params![&m.hash.0[..], m.idx, own],
            )
            .map_err(internal)?;
        }
    }
    Ok(())
}

/// The names of the members with holes that `m` reaches through `deps` (`m` itself included
/// when `inclusive`), sorted and each once. A member no current term name points at shows the
/// name it was defined under. Walks only members with a row, so it costs what it finds.
pub(crate) fn reached(conn: &Connection, m: MemberRef, inclusive: bool) -> DbResult<Vec<String>> {
    let mut names: Vec<String> = reached_members(conn, m, inclusive)?
        .into_iter()
        .map(|(name, _)| name)
        .collect();
    names.dedup();
    Ok(names)
}

/// `reached`, each name with its member's hole labels in number order (`f (?1, ?acc)`), for
/// `build.has_holes`. A name shared by two members (an alias of an old version) shows once
/// for each distinct set of labels.
pub(crate) fn reached_labelled(conn: &Connection, m: MemberRef) -> DbResult<Vec<String>> {
    labelled(conn, reached_members(conn, m, true)?)
}

/// The members of `ms` that hold holes themselves, labelled as `reached_labelled` labels them,
/// sorted by name. A data type's via functions are named, not `deps`, so no row follows them:
/// `build` asks this of every member it lowered.
pub(crate) fn holed_labelled(
    conn: &Connection,
    ms: impl IntoIterator<Item = MemberRef>,
) -> DbResult<Vec<String>> {
    let mut stmt = conn
        .prepare_cached(
            "SELECT COALESCE(n.name, m.display_name)
             FROM holes ho
             JOIN members m ON m.hash = ho.hash AND m.idx = ho.idx
             LEFT JOIN names n ON n.kind = 'term' AND n.hash = ho.hash AND n.idx = ho.idx
             WHERE ho.hash = ?1 AND ho.idx = ?2 AND ho.count > 0",
        )
        .map_err(internal)?;
    let mut found = Vec::new();
    for m in ms {
        let names = stmt
            .query_map(params![&m.hash.0[..], m.idx], |r| r.get::<_, String>(0))
            .map_err(internal)?;
        for name in names {
            found.push((name.map_err(internal)?, m));
        }
    }
    found.sort();
    labelled(conn, found)
}

/// Each `(name, member)` as `name (?1, ?acc)`, each text once.
fn labelled(conn: &Connection, found: Vec<(String, MemberRef)>) -> DbResult<Vec<String>> {
    let mut out: Vec<String> = Vec::new();
    for (name, h) in found {
        let labels = member_labels(conn, h)?;
        let shown = if labels.is_empty() {
            name
        } else {
            format!("{name} ({})", labels.join(", "))
        };
        if !out.contains(&shown) {
            out.push(shown);
        }
    }
    Ok(out)
}

/// The labels of member `m`'s own holes in number order, a named hole once, read from its
/// stored source. Empty for a member that is not a `def`.
fn member_labels(conn: &Connection, m: MemberRef) -> DbResult<Vec<String>> {
    let row = member(conn, m)?
        .ok_or_else(|| internal(format!("member {m:?} has a holes row but no member row")))?;
    let forms = parse_program(&row.source).map_err(|ds| {
        internal(format!(
            "`{}`'s stored source does not parse: {}",
            row.display_name,
            ds.iter()
                .map(|d| d.message.as_str())
                .collect::<Vec<_>>()
                .join("; ")
        ))
    })?;
    let mut labels: Vec<String> = Vec::new();
    if let Some(TopLevel::Def(d)) = forms.first() {
        for h in alang_syntax::holes_in(&d.body) {
            let l = h.label();
            if !labels.contains(&l) {
                labels.push(l);
            }
        }
    }
    Ok(labels)
}

/// `reached`'s names with their members, sorted by name.
fn reached_members(
    conn: &Connection,
    m: MemberRef,
    inclusive: bool,
) -> DbResult<Vec<(String, MemberRef)>> {
    if row(conn, m)?.is_none() {
        return Ok(Vec::new());
    }
    let mut stmt = conn
        .prepare_cached(
            "WITH RECURSIVE reach(h, i) AS (
               SELECT ?1, ?2
               UNION
               SELECT d.to_hash, d.to_idx FROM deps d
                 JOIN reach r ON d.from_hash = r.h AND d.from_idx = r.i
                 JOIN holes x ON x.hash = d.to_hash AND x.idx = d.to_idx)
             SELECT DISTINCT COALESCE(n.name, m.display_name), r.h, r.i
             FROM reach r
             JOIN holes ho ON ho.hash = r.h AND ho.idx = r.i AND ho.count > 0
             JOIN members m ON m.hash = r.h AND m.idx = r.i
             LEFT JOIN names n ON n.kind = 'term' AND n.hash = r.h AND n.idx = r.i
             WHERE ?3 OR NOT (r.h = ?1 AND r.i = ?2)
             ORDER BY 1, 2, 3",
        )
        .map_err(internal)?;
    let rows = stmt
        .query_map(params![&m.hash.0[..], m.idx, inclusive], |r| {
            Ok((r.get(0)?, member_at(r, 1)?))
        })
        .map_err(internal)?;
    rows.collect::<Result<_, _>>().map_err(internal)
}

/// After `name` (of `kind`) is bound to `m` and its todo entry cleared: the TH1 todo entry it
/// needs, if any. A primary-key lookup, unless `m` reaches holes. `summary` describes `m`'s own
/// holes (`` `f` has 1 hole: ?1 : Int ``).
pub(crate) fn mark(
    conn: &Connection,
    kind: Kind,
    name: &str,
    m: MemberRef,
    summary: impl FnOnce() -> String,
) -> DbResult<()> {
    match row(conn, m)? {
        None => Ok(()),
        Some(own) if own > 0 => set_todo(conn, kind, name, &format!("{HOLE}: {}", summary())),
        Some(_) => match reached(conn, m, false)?.first() {
            Some(first) => set_todo(conn, kind, name, &dependency_reason(first)),
            // A row with no holes behind it: only a corrupt image has one.
            None => Err(internal(format!(
                "`{name}` reaches holes, but none was found"
            ))),
        },
    }
}

fn dependency_reason(first: &str) -> String {
    format!("{HOLE_DEPENDENCY}: depends on a definition with holes (`{first}`)")
}

/// Rewrites every TH1 todo entry with the current names, after a rename: a `type.hole` entry
/// names its own definition, a `type.hole_dependency` one the first definition it reaches.
pub(crate) fn refresh(conn: &Connection) -> DbResult<()> {
    for (kind, name, reason) in todos(conn)? {
        let Some((code, _)) = reason.split_once(':') else {
            continue;
        };
        let Some(m) = get_name(conn, kind, &name)? else {
            continue;
        };
        let fresh = if code == HOLE {
            // `type.hole: `old` has …`: the summary's own name.
            match reason
                .strip_prefix(&format!("{HOLE}: `"))
                .and_then(|r| r.split_once("` has "))
            {
                Some((_, rest)) => format!("{HOLE}: `{name}` has {rest}"),
                None => continue,
            }
        } else if code == HOLE_DEPENDENCY {
            match reached(conn, m, false)?.first() {
                Some(first) => dependency_reason(first),
                None => continue,
            }
        } else {
            continue;
        };
        if fresh != reason {
            set_todo(conn, kind, &name, &fresh)?;
        }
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
                fix: None,
            });
        }
    }
    Ok(out)
}

/// `` `f` has 2 holes: ?1 : Int, ?acc : (List a) ``, from the checker's reports. The types
/// print with full names, as the checker prints them (`geo.Shape`); hole reports (`HoleInfo`)
/// shorten them as `view` would.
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
        assert!(is_own_hole_reason("type.hole: `f` has 1 hole: ?1 : Int"));
        assert!(!is_own_hole_reason(
            "type.hole_dependency: depends on a definition with holes (`f`)"
        ));
    }
}
