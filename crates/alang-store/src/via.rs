//! The data options' store side (L1, A1): who names a definition as a via function, rename
//! guards, and dropping check results a via function's move made stale.
//!
//! A type's options name their functions relative to the type's namespace, and the type is
//! known by its canonical name (`view::member_name`), so what a via name means can change
//! without the type's hash changing: when the function's name is rebound, or when the
//! canonical name moves to a twin in another namespace (A1.4, A1.5). `Watch` notices both.

use std::collections::{HashMap, HashSet};

use alang_syntax::{AstPath, Diagnostic, Expr, Form, LawDecl, namespace_of, qualify};
use alang_types::{ViaRole, check_via, via_home};
use rusqlite::{Connection, params};

use crate::codebase::Codebase;
use crate::db::{
    DbResult, Kind, MemberRef, dependents, get_name, internal, member, names, names_pointing_to,
    spec_key,
};
use crate::hash::Hash;
use crate::hir::{HData, HOptions};
use crate::props::{PreparedProp, PropInfo, prepare_props, spec_target, store_prop};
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

/// The first problem with the options that name `term` as a via function, checked against the
/// current names: after a change to `term` that is not a move, such as dropping its assumption
/// (which can give it `div`, A2).
pub(crate) fn revalidate_users(conn: &Connection, term: &str) -> DbResult<Option<Diagnostic>> {
    let users = users(conn, term)?;
    if users.is_empty() {
        return Ok(None);
    }
    let view = load_view(conn, &[])?;
    for (t, _, role) in users {
        let Some(d) = view.env.data(&t) else { continue };
        let at = AstPath::root(t.clone()).child(role.option());
        if let Some(e) = alang_types::check_via_role(&view.env, d, &t, role, &at) {
            return Ok(Some(e));
        }
    }
    Ok(None)
}

/// After a propagation whose names include the data types `moved` (each the first time, with
/// the member it replaced), the first problem with the data options it leaves; nothing when no
/// data type moved. A via function of a moved type that went to `todo` is one (A1.4): its name
/// still points at a version typed at the old type. (A via function of a type that did not
/// move goes to todo like any other dependent: its type still names the old version, which is
/// valid.) Otherwise, each moved type's options (under every name it is known by), checked
/// against its via functions as they moved.
pub(crate) fn revalidate_moved(
    conn: &Connection,
    moved: &[crate::codebase::Moved],
    todo: &[crate::codebase::TodoItem],
) -> DbResult<()> {
    let mut data: Vec<(&str, Option<MemberRef>)> = Vec::new();
    for m in moved.iter().filter(|m| m.kind == Kind::Data) {
        if !m.name.contains('#') && !data.iter().any(|(n, _)| *n == m.name) {
            data.push((&m.name, m.old));
        }
    }
    if data.is_empty() {
        return Ok(());
    }
    let is_moved = |n: &str| data.iter().any(|(m, _)| *m == n);
    let updated = data
        .iter()
        .map(|(n, _)| *n)
        .collect::<Vec<_>>()
        .join("`, `");
    let rel_of = |key: &str, f: &'_ str| -> String {
        crate::libs::relative(namespace_of(key), f)
            .unwrap_or(f)
            .to_string()
    };
    // The steps to change a moved type `key` and its via function `f` together.
    let three_steps = |key: &str, role: ViaRole, f: &str| {
        let option = role.option();
        let rel = rel_of(key, f);
        format!(
            "to change `{key}` and `{f}` together, update `{key}` without `({option} {rel})` first, then update `{f}` against the new `{key}`, then update `{key}` to name it again"
        )
    };
    for t in todo.iter().filter(|t| t.kind == Kind::Term) {
        let mut user = None;
        for (key, m, role) in users(conn, &t.name)? {
            if is_moved(&key) || is_moved(&member_name(conn, Kind::Data, m)?) {
                user = Some((key, role));
                break;
            }
        }
        let Some((key, role)) = user else {
            continue;
        };
        let code = role.code();
        let f = &t.name;
        let reason = t
            .reason
            .strip_prefix(code)
            .and_then(|r| r.strip_prefix(": "))
            .unwrap_or(&t.reason);
        let steps = three_steps(&key, role, f);
        return Err(Diagnostic::new(
            code,
            format!(
                "`{f}` is `{key}`'s {}, and it does not check against the updated `{updated}`: {reason}",
                role.option()
            ),
        )
        .at_path(&AstPath::root(key.clone()).child(role.option()))
        .hint(format!(
            "change the update so that `{f}` still checks, or {steps}"
        )));
    }
    let view = load_view(conn, &[])?;
    let mut groups = HashMap::new();
    for (key, info) in &view.env.types {
        let alang_types::TypeInfo::Data(d) = info else {
            continue;
        };
        let Some(&(_, old)) = data
            .iter()
            .find(|(n, _)| *n == key.as_str())
            .or_else(|| data.iter().find(|(n, _)| *n == d.name.as_str()))
        else {
            continue;
        };
        let at = |r: ViaRole| AstPath::root(key.clone()).child(r.option());
        let Some(e) = check_via(&view.env, d, key, &at).into_iter().next() else {
            continue;
        };
        let role = if e
            .path
            .as_deref()
            .is_some_and(|p| p.ends_with("generate-via"))
        {
            ViaRole::Generate
        } else {
            ViaRole::Canonical
        };
        let f = role.function_for(d, key).unwrap_or_default();
        // The steps help only with a bound function the type named before: one it names for
        // the first time (missing, or outside its home) is fixed as check_via's hint says.
        let named_before = match old {
            Some(o) => {
                rel(&options(conn, &mut groups, o)?, role).is_some_and(|r| full(key, r) == f)
            }
            None => false,
        };
        if !named_before || get_name(conn, Kind::Term, &f)?.is_none() {
            return Err(e);
        }
        let hint = match e.hint.as_deref() {
            Some(h) => format!("{h}; {}", three_steps(key, role, &f)),
            None => three_steps(key, role, &f),
        };
        return Err(e.hint(hint));
    }
    Ok(())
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
            let hint = if via_home(&t, new) {
                let rel_new = crate::libs::relative(namespace_of(&t), new).unwrap_or(new);
                format!(
                    "a type names `{old}` as its {option} (`{t}`): define `{new}` as `{old}` is, update `{t}` to `({option} {rel_new})`, then rename or retire `{old}`"
                )
            } else {
                // `new` could not serve `t`, wherever it is defined (A1.1).
                let ns = namespace_of(&t);
                let home = if ns.is_empty() {
                    "the root namespace or under `internal`".to_string()
                } else {
                    format!("`{ns}` or under `{ns}.internal`")
                };
                format!(
                    "a type names `{old}` as its {option} (`{t}`), and its {option} must live in {home}: pick a new name there, define it as `{old}` is, update `{t}`'s option to it, then rename or retire `{old}`"
                )
            };
            Ok(Some(
                Diagnostic::new(
                    "store.via_rename",
                    format!(
                        "`{t}` names `{old}` as its {option}, so renaming `{old}` to `{new}` would leave `{t}` without it"
                    ),
                )
                .at_path(&AstPath::root(old))
                .hint(hint),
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
            // Only a move between current names re-validates. A type with no current name
            // before was declared in this batch, and `check_options` checked it under its name;
            // one with no current name after has no users that name it.
            if a.canonical != b.canonical
                && !b.canonical.contains('#')
                && !a.canonical.contains('#')
            {
                moved_names.push(a.canonical);
            }
        }
        invalidate(conn, &stale)?;
        if moved_names.is_empty() {
            return Ok(());
        }
        let view = load_view(conn, &[])?;
        for key in &moved_names {
            let Some(d) = view.env.data(key) else {
                continue;
            };
            let at = |r: ViaRole| AstPath::root(key.clone()).child(r.option());
            // The first problem only: `bind`'s callers take one diagnostic, and fixing one
            // option and retrying shows the next.
            if let Some(e) = check_via(&view.env, d, key, &at).into_iter().next() {
                let why = format!(
                    "`{key}` is now the type's canonical name, so its options name the definitions in its namespace"
                );
                let hint = match e.hint.as_deref() {
                    Some(h) => format!("{h}; {why}"),
                    None => why,
                };
                return Err(e.hint(hint));
            }
        }
        Ok(())
    }
}

/// Deletes the `checks`, `proofs` and `adequacy` rows of every member that depends on one of
/// `types`, transitively: their properties ran with the old via functions, and (V5.1 item 2)
/// a proof over an opaque input went through the old generate-via. A modular row needs
/// nothing: its validity rebuilds the current query (which holds the generate-via's body
/// when it is inlined), and its axioms must currently be proved (when it is abstracted).
///
/// An adequacy row is keyed by its subject and its properties' [`spec_key`]. A row
/// goes when its subject is stale; when a stale spec row's target is its subject (the spec's
/// definition need not depend on the type); or when its key is a stale law's (a law's
/// adequacy runs it alone against a target it names, which need not be stale).
pub(crate) fn invalidate(conn: &Connection, types: &[MemberRef]) -> DbResult<()> {
    if types.is_empty() {
        return Ok(());
    }
    let mut stack: Vec<MemberRef> = types.to_vec();
    let mut stale: HashSet<MemberRef> = HashSet::new();
    while let Some(m) = stack.pop() {
        if stale.insert(m) {
            stack.extend(dependents(conn, m)?);
        }
    }
    let mut subjects = stale.clone();
    let mut law_keys: HashSet<Hash> = HashSet::new();
    for m in &stale {
        match member(conn, *m)?.map(|r| r.kind) {
            Some(Kind::Spec) => {
                for (row, r) in names_pointing_to(conn, Kind::Spec, &m.hash)? {
                    if r == *m
                        && let Some(t) = get_name(conn, Kind::Term, spec_target(&row))?
                    {
                        subjects.insert(t);
                    }
                }
            }
            Some(Kind::Law) => {
                law_keys.insert(spec_key(&[*m]));
            }
            _ => {}
        }
    }
    // The property side is the key's prefix; the implementation side is not indexed, so
    // each table is scanned once.
    for m in &stale {
        for table in ["checks", "proofs"] {
            conn.execute(
                &format!("DELETE FROM {table} WHERE prop_hash = ?1 AND prop_idx = ?2"),
                params![&m.hash.0[..], m.idx],
            )
            .map_err(internal)?;
        }
    }
    let key = |h: Vec<u8>, i: u32| -> Option<MemberRef> {
        Some(MemberRef {
            hash: Hash(h.try_into().ok()?),
            idx: i,
        })
    };
    let rowids = |sql: &str, keep: &dyn Fn(&rusqlite::Row) -> rusqlite::Result<bool>| {
        let mut st = conn.prepare(sql).map_err(internal)?;
        let rows = st
            .query_map([], |r| Ok((r.get::<_, i64>(0)?, keep(r)?)))
            .map_err(internal)?;
        let mut out = Vec::new();
        for r in rows {
            let (id, drop) = r.map_err(internal)?;
            if drop {
                out.push(id);
            }
        }
        Ok::<_, Diagnostic>(out)
    };
    let checks = rowids("SELECT rowid, impl_hash, impl_idx FROM checks", &|r| {
        Ok(key(r.get(1)?, r.get(2)?).is_some_and(|m| stale.contains(&m)))
    })?;
    let proofs = rowids("SELECT rowid, impl_hash, impl_idx FROM proofs", &|r| {
        Ok(key(r.get(1)?, r.get(2)?).is_some_and(|m| stale.contains(&m)))
    })?;
    let adequacy = rowids(
        "SELECT rowid, impl_hash, impl_idx, spec_key FROM adequacy",
        &|r| {
            let subject = key(r.get(1)?, r.get(2)?).is_some_and(|m| subjects.contains(&m));
            let k: Vec<u8> = r.get(3)?;
            let law = <[u8; 32]>::try_from(k).is_ok_and(|k| law_keys.contains(&Hash(k)));
            Ok(subject || law)
        },
    )?;
    for (table, ids) in [
        ("checks", checks),
        ("proofs", proofs),
        ("adequacy", adequacy),
    ] {
        for id in ids {
            conn.execute(&format!("DELETE FROM {table} WHERE rowid = ?1"), [id])
                .map_err(internal)?;
        }
    }
    Ok(())
}

/// The current data types with both options, by canonical name, each with the full names of
/// its generate-via and canonical-via functions, in name order. Twins are one type (A1.5).
fn round_trip_types(
    conn: &Connection,
    keep: &dyn Fn(&str) -> bool,
) -> DbResult<Vec<(String, String, String)>> {
    let mut groups = HashMap::new();
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for (_, m) in names(conn, Kind::Data)? {
        if !seen.insert(m) {
            continue;
        }
        let o = options(conn, &mut groups, m)?;
        let (Some(f), Some(g)) = (&o.generate_via, &o.canonical_via) else {
            continue;
        };
        let t = member_name(conn, Kind::Data, m)?;
        if keep(&t) {
            out.push((full(&t, f), full(&t, g), t));
        }
    }
    out.sort_by(|a, b| a.2.cmp(&b.2));
    Ok(out)
}

/// The name a type's round-trip law is reported as (A8).
pub(crate) fn round_trip_name(ty: &str) -> String {
    format!("{ty}/round-trip")
}

/// `(fn (v) (eq (F (G v)) v))`, with a parameter name that is neither F nor G.
fn round_trip_body(f: &str, g: &str) -> Expr {
    let v = (0..)
        .map(|i| {
            if i == 0 {
                "v".to_string()
            } else {
                format!("v{i}")
            }
        })
        .find(|v| v != f && v != g)
        .unwrap_or_default();
    let var = |n: &str| Expr::Var(n.to_string());
    let call = |n: &str, a: Expr| Expr::App(Box::new(var(n)), vec![a]);
    Expr::Fn(
        vec![v.clone()],
        Box::new(Expr::App(
            Box::new(var("eq")),
            vec![call(f, call(g, var(&v))), var(&v)],
        )),
    )
}

/// A type's round-trip law (A8): ready to check, or one that does not check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RoundTrip {
    Law(PropInfo),
    /// The law `name` (`T/round-trip`) does not check, `why`. Define time and every move of a
    /// via function refuse the options that cause this (`type.bad_canonical_via`), so only a
    /// corrupt or forged image, or a checker bug, has one; it is reported as that law's
    /// failure, never as the whole check's.
    Broken {
        name: String,
        why: Diagnostic,
    },
}

impl RoundTrip {
    pub fn law(self) -> Option<PropInfo> {
        match self {
            RoundTrip::Law(p) => Some(p),
            RoundTrip::Broken { .. } => None,
        }
    }
}

/// The round-trip laws of the types `keep` accepts, checked and hashed through the law path
/// (`prepare_props`), not stored; a law that does not check is `Err((name, why))`.
fn prepare_round_trips(
    conn: &Connection,
    keep: &dyn Fn(&str) -> bool,
) -> DbResult<Vec<Result<PreparedProp, (String, Diagnostic)>>> {
    let types = round_trip_types(conn, keep)?;
    if types.is_empty() {
        return Ok(Vec::new());
    }
    let view = load_view(conn, &[])?;
    let mut out = Vec::new();
    for (f, g, t) in types {
        let name = round_trip_name(&t);
        let law = Form::Law(LawDecl {
            name: name.clone(),
            body: round_trip_body(&f, &g),
        });
        let prepared = prepare_props(conn, &view, &law, false)
            .map_err(|ds| ds.into_iter().next())
            .and_then(|mut ps| ps.pop().ok_or(None));
        out.push(prepared.map_err(|d| {
            let d = d.unwrap_or_else(|| internal("a round-trip law failed without a diagnostic"));
            let why =
                format!("`{t}`'s round-trip law `(fn (v) (eq ({f} ({g} v)) v))` does not check");
            let hint = match d.hint.as_deref() {
                Some(h) => format!("{why}: {h}"),
                None => format!("{why}: make `{g}` return the type `{f}` takes"),
            };
            (name, d.hint(hint))
        }));
    }
    Ok(out)
}

fn round_trip(r: Result<&PreparedProp, &(String, Diagnostic)>) -> RoundTrip {
    match r {
        Ok(p) => RoundTrip::Law(PropInfo {
            kind: Kind::Law,
            name: p.name.clone(),
            member: p.member(),
            target: None,
        }),
        Err((name, why)) => RoundTrip::Broken {
            name: name.clone(),
            why: why.clone(),
        },
    }
}

impl Codebase {
    /// Each current type with both generate-via and canonical-via has a round-trip law (A8),
    /// `(fn (v) (eq (F (G v)) v))` with F and G in full, reported as `T/round-trip`. Its group,
    /// member and dependencies are stored, and no name is bound to it, so its check records
    /// are keyed by its hash and move when F or G does. A law that does not check is the
    /// error (see [`Codebase::via_laws_of`] for one result per law).
    ///
    /// A named law with the same body has the same hash, so the two share one member and its
    /// records; the member's display name is whichever name stored it first.
    pub fn via_laws(&mut self) -> Result<Vec<PropInfo>, Diagnostic> {
        self.via_laws_of(&|_| true)?
            .into_iter()
            .map(|r| match r {
                RoundTrip::Law(p) => Ok(p),
                RoundTrip::Broken { why, .. } => Err(why),
            })
            .collect()
    }

    /// The round-trip laws of the types (by canonical name) `keep` accepts, each stored as
    /// [`Codebase::via_laws`] stores it, or `Broken`.
    pub fn via_laws_of(
        &mut self,
        keep: &dyn Fn(&str) -> bool,
    ) -> Result<Vec<RoundTrip>, Diagnostic> {
        let ps = prepare_round_trips(&self.conn, keep)?;
        for p in ps.iter().flatten() {
            store_prop(&self.conn, p)?;
        }
        Ok(ps.iter().map(|r| round_trip(r.as_ref())).collect())
    }

    /// [`Codebase::via_laws_of`] without storing anything, for readers of cached results: the
    /// laws' hashes are the same.
    pub fn known_via_laws(
        &self,
        keep: &dyn Fn(&str) -> bool,
    ) -> Result<Vec<RoundTrip>, Diagnostic> {
        Ok(prepare_round_trips(&self.conn, keep)?
            .iter()
            .map(|r| round_trip(r.as_ref()))
            .collect())
    }
}

/// Whether the definition `def` can serve the data member `data` as its `role` function: its
/// argument (canonical-via) or its result (generate-via) is exactly that type.
fn serves(def: &crate::hir::HDef, data: MemberRef, role: ViaRole) -> bool {
    use crate::hir::{HTy, TyRef};
    let HTy::Fun(arg, _, res) = &def.scheme.ty else {
        return false;
    };
    let t = match role {
        ViaRole::Canonical => arg,
        ViaRole::Generate => res,
    };
    matches!(
        t.as_ref(),
        HTy::Con(TyRef::Data { group, index }, _) if *group == data.hash && *index == data.idx
    )
}

impl Codebase {
    /// The member that is the `role` function of the data member `data`, whose option names
    /// it `name` (in full): the one bound to `name` when it serves `data`, as it does for a
    /// current type; otherwise the newest member ever bound to `name` (or stored under it) that
    /// does. An old version of a type, still used by code in todo, keeps its own via functions
    /// this way, as the rest of that code keeps its old meaning. `None` when no member does.
    pub fn via_member_for(
        &self,
        name: &str,
        data: MemberRef,
        role: ViaRole,
    ) -> Result<Option<MemberRef>, Diagnostic> {
        let fits = |m: MemberRef| -> DbResult<bool> {
            Ok(crate::view::load_term_group(&self.conn, m.hash)?
                .get(m.idx as usize)
                .is_some_and(|d| serves(d, data, role)))
        };
        if let Some(m) = get_name(&self.conn, Kind::Term, name)?
            && fits(m)?
        {
            return Ok(Some(m));
        }
        // The fallback for stale code only: the log has no index on names, and members none on
        // display names, so each is scanned once.
        let mut st = self
            .conn
            .prepare(
                "SELECT new_hash, new_idx FROM name_log WHERE kind = 'term' AND name = ?1 \
                 AND new_hash IS NOT NULL ORDER BY seq DESC",
            )
            .map_err(internal)?;
        let logged: Vec<MemberRef> = st
            .query_map([name], |r| crate::db::member_at(r, 0))
            .and_then(|rows| rows.collect())
            .map_err(internal)?;
        let mut st = self
            .conn
            .prepare(
                "SELECT hash, idx FROM members WHERE kind = 'term' AND display_name = ?1 \
                 ORDER BY rowid DESC",
            )
            .map_err(internal)?;
        let stored: Vec<MemberRef> = st
            .query_map([name], |r| crate::db::member_at(r, 0))
            .and_then(|rows| rows.collect())
            .map_err(internal)?;
        let mut seen = HashSet::new();
        for m in logged.into_iter().chain(stored) {
            if seen.insert(m) && fits(m)? {
                return Ok(Some(m));
            }
        }
        Ok(None)
    }
}
