//! The data options' store side (L1, A1): who names a definition as a via function, rename
//! guards, and dropping check results a via function's move made stale.
//!
//! A type's options name their functions relative to the type's namespace, and the type is
//! known by its canonical name (`view::member_name`), so what a via name means can change
//! without the type's hash changing: when the function's name is rebound, or when the
//! canonical name moves to a twin in another namespace (A1.4, A1.5). `Watch` notices both.

use std::collections::{HashMap, HashSet};

use alang_syntax::{AstPath, Diagnostic, namespace_of, qualify};
use alang_types::{ViaRole, check_via, via_home};
use rusqlite::{Connection, params};

use crate::db::{DbResult, Kind, MemberRef, dependents, get_name, internal, names};
use crate::hash::Hash;
use crate::hir::{HData, HOptions};
use crate::view::{load_data_group, load_view, member_name};

/// The relative name `o` gives for `role`.
pub(crate) fn rel(o: &HOptions, role: ViaRole) -> Option<&str> {
    match role {
        ViaRole::Generate => o.generate_via.as_deref(),
        ViaRole::Canonical => o.canonical_via.as_deref(),
    }
}

/// The full name the relative via name `r` stands for in the type known as `ty`.
fn full(ty: &str, r: &str) -> String {
    qualify(namespace_of(ty), r)
}

/// The options of data member `m`, decoding each group once.
fn options(
    conn: &Connection,
    groups: &mut HashMap<Hash, Vec<HData>>,
    m: MemberRef,
) -> DbResult<HOptions> {
    if let std::collections::hash_map::Entry::Vacant(e) = groups.entry(m.hash) {
        e.insert(load_data_group(conn, m.hash)?);
    }
    groups[&m.hash]
        .get(m.idx as usize)
        .map(|d| d.options.clone())
        .ok_or_else(|| internal("member index out of range"))
}

/// The current data types `(name, member, role)` whose via option, under that name, is one of
/// `terms`. Only a type in a term's namespace or its owner (A1.1) can name it, so only those
/// are decoded.
fn users_of(conn: &Connection, terms: &[&str]) -> DbResult<Vec<(String, MemberRef, ViaRole)>> {
    let mut out = Vec::new();
    if terms.is_empty() {
        return Ok(out);
    }
    let mut groups = HashMap::new();
    for (n, m) in names(conn, Kind::Data)? {
        if !terms.iter().any(|t| via_home(&n, t)) {
            continue;
        }
        let o = options(conn, &mut groups, m)?;
        for role in ViaRole::ALL {
            if let Some(r) = rel(&o, role)
                && terms.contains(&full(&n, r).as_str())
            {
                out.push((n.clone(), m, role));
            }
        }
    }
    Ok(out)
}

/// The current data types (name, member, role) whose generate-via or canonical-via is `term`.
pub(crate) fn users(conn: &Connection, term: &str) -> DbResult<Vec<(String, MemberRef, ViaRole)>> {
    users_of(conn, &[term])
}

/// `store.via_rename` when renaming `kind` `old` to `new` changes what a type's via name
/// resolves to: renaming a via function, or moving a type with via options to another
/// namespace (A1.3).
pub(crate) fn refuse_rename(
    conn: &Connection,
    kind: Kind,
    old: &str,
    new: &str,
) -> DbResult<Option<Diagnostic>> {
    match kind {
        Kind::Term => {
            let Some((t, _, role)) = users(conn, old)?.into_iter().next() else {
                return Ok(None);
            };
            let option = role.option();
            let rel_new = crate::libs::relative(namespace_of(&t), new).unwrap_or(new);
            Ok(Some(
                Diagnostic::new(
                    "store.via_rename",
                    format!(
                        "`{t}` names `{old}` as its {option}, so renaming `{old}` to `{new}` would leave `{t}` without it"
                    ),
                )
                .at_path(&AstPath::root(old))
                .hint(format!(
                    "a type names `{old}` as its {option} (`{t}`): define `{new}` as `{old}` is, update `{t}` to `({option} {rel_new})`, then `{old}` is free to rename"
                )),
            ))
        }
        Kind::Data if namespace_of(old) != namespace_of(new) => {
            let Some(m) = get_name(conn, kind, old)? else {
                return Ok(None);
            };
            let o = options(conn, &mut HashMap::new(), m)?;
            let Some((role, r)) = ViaRole::ALL
                .into_iter()
                .find_map(|role| rel(&o, role).map(|r| (role, r)))
            else {
                return Ok(None);
            };
            Ok(Some(
                Diagnostic::new(
                    "store.via_rename",
                    format!(
                        "`{old}` names `{}` as its {}, relative to its namespace, so moving it to `{}` would change what that name means",
                        full(old, r),
                        role.option(),
                        namespace_of(new)
                    ),
                )
                .at_path(&AstPath::root(old))
                .hint(format!(
                    "move `{old}` and its via functions together with rename_namespace"
                )),
            ))
        }
        _ => Ok(None),
    }
}

/// `store.via_rename` when a namespace rename (`moved` gives each name's new name, or `None`
/// for a name that stays) moves exactly one of a type and its via functions (A1.3).
pub(crate) fn refuse_split(
    conn: &Connection,
    moved: &dyn Fn(&str) -> Option<String>,
) -> DbResult<Option<Diagnostic>> {
    let mut groups = HashMap::new();
    for (n, m) in names(conn, Kind::Data)? {
        let o = options(conn, &mut groups, m)?;
        for role in ViaRole::ALL {
            let Some(r) = rel(&o, role) else { continue };
            let f = full(&n, r);
            let (t_moves, f_moves) = (moved(&n).is_some(), moved(&f).is_some());
            if t_moves == f_moves {
                continue;
            }
            let (goes, stays) = if t_moves { (&n, &f) } else { (&f, &n) };
            return Ok(Some(
                Diagnostic::new(
                    "store.via_rename",
                    format!(
                        "`{n}` names `{f}` as its {}, and the rename would move `{goes}` but not `{stays}`",
                        role.option()
                    ),
                )
                .at_path(&AstPath::root(n.as_str()))
                .hint(format!(
                    "rename a namespace that holds both `{n}` and `{f}`, or first point `{n}`'s {} at a definition that moves with it",
                    role.option()
                )),
            ));
        }
    }
    Ok(None)
}

/// What a data member's via names mean now: its canonical name and the members its functions
/// resolve to under it.
#[derive(Debug, PartialEq, Eq)]
struct Resolved {
    canonical: String,
    fns: Vec<(ViaRole, Option<MemberRef>)>,
}

fn resolve(
    conn: &Connection,
    groups: &mut HashMap<Hash, Vec<HData>>,
    m: MemberRef,
) -> DbResult<Option<Resolved>> {
    let o = options(conn, groups, m)?;
    if o.generate_via.is_none() && o.canonical_via.is_none() {
        return Ok(None);
    }
    let canonical = member_name(conn, Kind::Data, m)?;
    let mut fns = Vec::new();
    for role in ViaRole::ALL {
        if let Some(r) = rel(&o, role) {
            fns.push((role, get_name(conn, Kind::Term, &full(&canonical, r))?));
        }
    }
    Ok(Some(Resolved { canonical, fns }))
}

/// The via meaning of some data members, taken before names are rebound; `after` compares.
pub(crate) struct Watch {
    before: Vec<(MemberRef, Resolved)>,
}

impl Watch {
    /// Watches the data members `data` and the types that name one of `terms` as a via
    /// function, before their names are rebound.
    pub(crate) fn before(
        conn: &Connection,
        data: impl IntoIterator<Item = MemberRef>,
        terms: &[&str],
    ) -> DbResult<Watch> {
        let mut seen = HashSet::new();
        let members: Vec<MemberRef> = data
            .into_iter()
            .chain(users_of(conn, terms)?.into_iter().map(|(_, m, _)| m))
            .filter(|m| seen.insert(*m))
            .collect();
        let mut groups = HashMap::new();
        let mut before = Vec::new();
        for m in members {
            if let Some(r) = resolve(conn, &mut groups, m)? {
                before.push((m, r));
            }
        }
        Ok(Watch { before })
    }

    /// After the names are rebound: a watched type whose via functions now resolve to other
    /// members changed meaning without changing its hash, so the check results of everything
    /// that depends on it are dropped (A1.4). A type whose canonical name moved has its options
    /// re-validated under the new name; an invalid result is the error, which refuses the
    /// batch.
    pub(crate) fn after(self, conn: &Connection) -> DbResult<()> {
        let mut groups = HashMap::new();
        let mut stale = Vec::new();
        let mut moved_names = Vec::new();
        for (m, b) in self.before {
            let Some(a) = resolve(conn, &mut groups, m)? else {
                continue;
            };
            if a.fns != b.fns {
                stale.push(m);
            }
            if a.canonical != b.canonical && !b.canonical.contains('#') {
                moved_names.push(a.canonical);
            }
        }
        invalidate(conn, &stale)?;
        let moved_names: Vec<String> = moved_names
            .into_iter()
            .filter(|n| !n.contains('#'))
            .collect();
        if moved_names.is_empty() {
            return Ok(());
        }
        let view = load_view(conn, &[])?;
        for key in &moved_names {
            let Some(d) = view.env.data(key) else {
                continue;
            };
            let at = |r: ViaRole| AstPath::root(key.clone()).child(r.option());
            if let Some(e) = check_via(&view.env, d, key, &at).into_iter().next() {
                let hint = format!(
                    "{}; `{key}` is now the type's canonical name, so its options name the definitions in its namespace",
                    e.hint.as_deref().unwrap_or("fix the option")
                );
                return Err(e.hint(hint));
            }
        }
        Ok(())
    }
}

/// Deletes the `checks` and `adequacy` rows of every member that depends on one of `types`,
/// transitively: their properties ran with the old via functions.
pub(crate) fn invalidate(conn: &Connection, types: &[MemberRef]) -> DbResult<()> {
    let mut stack: Vec<MemberRef> = types.to_vec();
    let mut seen = HashSet::new();
    while let Some(m) = stack.pop() {
        if !seen.insert(m) {
            continue;
        }
        stack.extend(dependents(conn, m)?);
        let (h, i) = (&m.hash.0[..], m.idx);
        conn.execute(
            "DELETE FROM checks WHERE (prop_hash = ?1 AND prop_idx = ?2) OR (impl_hash = ?1 AND impl_idx = ?2)",
            params![h, i],
        )
        .map_err(internal)?;
        conn.execute(
            "DELETE FROM adequacy WHERE impl_hash = ?1 AND impl_idx = ?2",
            params![h, i],
        )
        .map_err(internal)?;
    }
    Ok(())
}
