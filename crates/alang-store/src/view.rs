//! Reconstructing a checker environment from the stored namespace.

use std::collections::hash_map::Entry;
use std::collections::{BTreeSet, HashMap};

use alang_syntax::{namespace_of, qualify};
use alang_types::{CtorInfo, DataInfo, Env, Labels, Scheme, SchemeVar, Ty, TypeInfo, letter_name};
use rusqlite::Connection;

use crate::batch::{HashedBatch, Resolve};
use crate::db::{DbResult, Kind, MemberRef, internal, member, names};
use crate::decode::{decode_data_group, decode_term_group};
use crate::hash::Hash;
use crate::hir::*;
use crate::refs::{data_refs, ty_refs};

/// The current namespace as the checker sees it.
pub(crate) struct View {
    pub env: Env,
    /// Every type name in `env` (current, or `Name#hash` for unnamed versions) → its member.
    pub data: HashMap<String, MemberRef>,
    /// Current definition names → members.
    pub terms: HashMap<String, MemberRef>,
    /// Each data member in `env` → its name there.
    pub data_names: HashMap<MemberRef, String>,
}

impl Resolve for View {
    fn data(&self, name: &str) -> Option<(Hash, u32)> {
        self.data.get(name).map(|m| (m.hash, m.idx))
    }

    fn term(&self, name: &str) -> Option<(Hash, u32)> {
        self.terms.get(name).map(|m| (m.hash, m.idx))
    }
}

pub(crate) fn load_data_group(conn: &Connection, hash: Hash) -> DbResult<Vec<HData>> {
    let (kind, bytes) = load_bytes(conn, hash)?;
    if kind != Kind::Data {
        return Err(internal(format!("group {hash} is not a data group")));
    }
    decode_data_group(&bytes).map_err(|e| internal(e.0))
}

pub(crate) fn load_term_group(conn: &Connection, hash: Hash) -> DbResult<Vec<HDef>> {
    let (kind, bytes) = load_bytes(conn, hash)?;
    let body = match kind {
        Kind::Term => &bytes[..],
        Kind::Spec | Kind::Law => crate::props::strip_prop_tag(kind, &bytes)
            .ok_or_else(|| internal(format!("group {hash} lacks its property tag")))?,
        Kind::Data | Kind::Assumption => {
            return Err(internal(format!("group {hash} is not a definition group")));
        }
    };
    decode_term_group(body).map_err(|e| internal(e.0))
}

fn load_bytes(conn: &Connection, hash: Hash) -> DbResult<(Kind, Vec<u8>)> {
    let (kind, bytes) =
        crate::db::group(conn, &hash)?.ok_or_else(|| internal(format!("missing group {hash}")))?;
    if Hash::of(&bytes) != hash {
        return Err(internal(format!(
            "group {hash} is corrupt: its bytes do not match its hash"
        )));
    }
    Ok((kind, bytes))
}

/// The environment's name for a constructor of the type named `type_name` (a current name, or
/// `Name#hash` for an old version) from its hashed name, which is relative to the type's
/// namespace: `geo.Circle` for `Circle` in `geo.Shape`, `geo.Circle#hash` in `geo.Shape#hash`.
pub fn ctor_namer(type_name: &str) -> impl Fn(&str) -> String + '_ {
    let (base, suffix) = match type_name.split_once('#') {
        Some((b, s)) => (b, Some(s)),
        None => (type_name, None),
    };
    let ns = namespace_of(base);
    move |rel| match suffix {
        Some(h) => format!("{}#{h}", qualify(ns, rel)),
        None => qualify(ns, rel),
    }
}

/// The display name of a member that has no current name.
pub(crate) fn unnamed(conn: &Connection, m: MemberRef) -> DbResult<String> {
    if let Some(n) = crate::prelude::prelude_name(m) {
        return Ok(n.to_string());
    }
    let row = member(conn, m)?
        .ok_or_else(|| internal(format!("missing member {:?}/{}", m.hash, m.idx)))?;
    Ok(format!("{}#{}", row.display_name, m.hash.short()))
}

/// A member's name in the environment: its prelude name, else its (first) current name, else
/// `Name#hash`. This must pick the same name `load_view` does.
pub(crate) fn member_name(conn: &Connection, kind: Kind, m: MemberRef) -> DbResult<String> {
    if let Some(n) = crate::prelude::prelude_name(m) {
        return Ok(n.to_string());
    }
    let mounts = mounts(conn)?;
    let rank = name_rank(&mounts);
    if let Some((n, _)) = crate::db::names_pointing_to(conn, kind, &m.hash)?
        .into_iter()
        .filter(|(_, r)| *r == m)
        .min_by_key(|(n, _)| rank(n))
    {
        return Ok(n);
    }
    unnamed(conn, m)
}

/// Builds the view of the current namespace, minus `exclude` (names about to be redefined, whose
/// old versions then appear under `Name#hash` names where still referenced).
pub(crate) fn load_view(conn: &Connection, exclude: &[(Kind, String)]) -> DbResult<View> {
    let excluded = |k: Kind, n: &str| exclude.iter().any(|(ek, en)| *ek == k && en == n);
    let cur_data: Vec<(String, MemberRef)> = names(conn, Kind::Data)?
        .into_iter()
        .filter(|(n, _)| !excluded(Kind::Data, n))
        .collect();
    let cur_terms: Vec<(String, MemberRef)> = names(conn, Kind::Term)?
        .into_iter()
        .filter(|(n, _)| !excluded(Kind::Term, n))
        .collect();

    let mut data_groups: HashMap<Hash, Vec<HData>> = HashMap::new();
    let mut term_groups: HashMap<Hash, Vec<HDef>> = HashMap::new();

    // Every data type reachable from the current names.
    let mut work: Vec<MemberRef> = cur_data.iter().map(|(_, m)| *m).collect();
    for (_, m) in &cur_terms {
        if let Entry::Vacant(e) = term_groups.entry(m.hash) {
            e.insert(load_term_group(conn, m.hash)?);
        }
        let def = term_groups[&m.hash]
            .get(m.idx as usize)
            .ok_or_else(|| internal("member index out of range"))?;
        let mut refs = BTreeSet::new();
        ty_refs(&def.scheme.ty, m.hash, &mut refs);
        work.extend(refs);
    }
    let mut closure: BTreeSet<MemberRef> = BTreeSet::new();
    while let Some(m) = work.pop() {
        if !closure.insert(m) {
            continue;
        }
        if let Entry::Vacant(e) = data_groups.entry(m.hash) {
            e.insert(load_data_group(conn, m.hash)?);
        }
        let d = data_groups[&m.hash]
            .get(m.idx as usize)
            .ok_or_else(|| internal("member index out of range"))?;
        work.extend(data_refs(d, m.hash));
    }

    // Names: current ones, else `Name#hash`.
    let mut data_names: HashMap<MemberRef, String> = HashMap::new();
    for (n, m) in crate::prelude::prelude_members() {
        data_names.insert(m, n.to_string());
    }
    let mounts = mounts(conn)?;
    let rank = name_rank(&mounts);
    let mut by_rank: Vec<&(String, MemberRef)> = cur_data.iter().collect();
    by_rank.sort_by_cached_key(|(n, _)| rank(n));
    for (n, m) in by_rank {
        data_names.entry(*m).or_insert_with(|| n.clone());
    }
    for m in &closure {
        if !data_names.contains_key(m) {
            data_names.insert(*m, unnamed(conn, *m)?);
        }
    }

    let mut env = Env::new();
    for m in &closure {
        let d = &data_groups[&m.hash][m.idx as usize];
        let name = data_names[m].clone();
        let row = member(conn, *m)?.ok_or_else(|| internal("missing member row"))?;
        let ctor_name = ctor_namer(&name);
        let mut ctors = Vec::new();
        for (i, c) in d.ctors.iter().enumerate() {
            let cname = ctor_name(&c.name);
            let fields = c
                .fields
                .iter()
                .map(|f| to_ty(f, m.hash, &data_names))
                .collect::<DbResult<Vec<_>>>()?;
            let result = c
                .result
                .iter()
                .map(|r| to_ty(r, m.hash, &data_names))
                .collect::<DbResult<Vec<_>>>()?;
            let scheme = Scheme {
                vars: (0..c.vars)
                    .map(|v| SchemeVar {
                        name: letter_name(v as usize),
                        first_order: false,
                        sendable: false,
                    })
                    .collect(),
                rows: c.row_vars,
                task_rows: vec![],
                ty: Ty::fun_n(fields.clone(), Ty::Con(name.clone(), result.clone())),
            };
            env.ctors.insert(cname.clone(), (name.clone(), i));
            ctors.push(CtorInfo {
                name: cname,
                type_name: name.clone(),
                index: i,
                fields,
                result,
                scheme,
            });
        }
        // The namer borrows `name`, which moves into the type below.
        drop(ctor_name);
        let params = (0..d.params).map(|i| letter_name(i as usize)).collect();
        env.types.insert(
            name.clone(),
            TypeInfo::Data(DataInfo {
                name,
                params,
                // Bit i of the mask: parameter i is a row (H10).
                row_params: (0..d.params)
                    .map(|i| i < 32 && (d.row_params >> i) & 1 == 1)
                    .collect(),
                ctors,
                first_order: row.first_order,
                negative: false,
            }),
        );
    }
    // Derived from the constructors, as when the types were checked from source.
    let loaded: Vec<String> = closure.iter().map(|m| data_names[m].clone()).collect();
    alang_types::mark_negative(&mut env, &loaded);
    let mut aliases: Vec<(String, MemberRef, Vec<String>)> = Vec::new();
    for (n, m) in &cur_data {
        if data_names[m] != *n {
            let ctors = data_groups[&m.hash][m.idx as usize]
                .ctors
                .iter()
                .map(|c| c.name.clone())
                .collect();
            aliases.push((n.clone(), *m, ctors));
        }
    }
    for (n, m) in &cur_terms {
        let def = &term_groups[&m.hash][m.idx as usize];
        env.globals
            .insert(n.clone(), def_scheme(def, m.hash, &data_names)?);
        let effects = labels(&def.effects)?;
        if !effects.is_empty() {
            env.effects.insert(n.clone(), effects);
        }
    }
    // An assumption that applies removes `div` from its term's rows (plan A11), and from what
    // evaluating it does; the stored type and hash are unchanged.
    for name in crate::assume::active(conn)? {
        env.assume_total(&name);
    }
    let mut view = View {
        env,
        data: data_names.iter().map(|(m, n)| (n.clone(), *m)).collect(),
        terms: cur_terms.into_iter().collect(),
        data_names,
    };
    for (n, m, ctors) in aliases {
        view.alias(&n, m, &ctors);
    }
    Ok(view)
}

impl View {
    /// Makes `name` another name of data member `m`, which the environment knows by its
    /// canonical name: structurally identical data types share a member (names are not
    /// hashed), so `name` and its constructors (`ctors`, relative to `name`'s namespace)
    /// resolve to that type, and code written with either name works. Does nothing when `m` is
    /// not in the environment.
    pub(crate) fn alias(&mut self, name: &str, m: MemberRef, ctors: &[String]) {
        let Some(canonical) = self.data_names.get(&m).cloned() else {
            return;
        };
        if canonical == name {
            return;
        }
        let Some(info) = self.env.types.get(&canonical).cloned() else {
            return;
        };
        let ctor_name = ctor_namer(name);
        for (i, c) in ctors.iter().enumerate() {
            self.env
                .ctors
                .entry(ctor_name(c))
                .or_insert_with(|| (canonical.clone(), i));
        }
        self.env.types.entry(name.to_string()).or_insert(info);
        self.data.entry(name.to_string()).or_insert(m);
    }
}

/// Orders the current names of one data member: the first is the one the environment uses.
/// A name outside every library mount comes first (user code prints its own names), then
/// sort order. A library being installed is not a mount yet while its own batch is checked,
/// so within that batch its names rank as a user's would.
pub(crate) fn name_rank<'a>(mounts: &'a [String]) -> impl Fn(&str) -> (bool, String) + 'a {
    move |n: &str| {
        let mounted = mounts.iter().any(|m| {
            n.strip_prefix(m.as_str())
                .is_some_and(|r| r.is_empty() || r.starts_with('.'))
        });
        (mounted, n.to_string())
    }
}

/// The mounts of the installed libraries.
pub(crate) fn mounts(conn: &Connection) -> DbResult<Vec<String>> {
    Ok(crate::libs::all_libs(conn)?
        .into_iter()
        .map(|l| l.mount)
        .collect())
}

/// Puts a batch's checked data types (`env`, hashed as `hashed`) into `view` as if stored.
/// Structurally identical data types share a member (names are not hashed), so a batch type
/// whose member the view already knows by a current name, or that another batch type with a
/// preferred name (`view::name_rank`) shares, becomes an alias of that type, as `load_view`
/// does for stored names: the batch's code then has the very type its other users have.
pub(crate) fn share_data(
    view: &mut View,
    mut env: alang_types::Env,
    hashed: &HashedBatch,
    mounts: &[String],
) {
    let rank = name_rank(mounts);
    let mut names: Vec<&(String, Hash, u32)> = hashed.data_names.iter().collect();
    names.sort_by_cached_key(|(n, ..)| rank(n));
    let mut renamed: HashMap<String, String> = HashMap::new();
    let mut aliases: Vec<(String, MemberRef, Vec<String>)> = Vec::new();
    let mut ours: std::collections::BTreeSet<MemberRef> = Default::default();
    for (n, h, i) in names {
        let m = MemberRef { hash: *h, idx: *i };
        match view.data_names.get(&m).cloned() {
            // A stored type the batch names better (a user's name for a library's type): the
            // batch's name becomes the type's, as it will be once stored.
            Some(c) if !c.contains('#') && !ours.contains(&m) && rank(n) < rank(&c) => {
                recanonicalize(&mut env, &c, n);
                view.data_names.insert(m, n.clone());
                view.data.insert(n.clone(), m);
                ours.insert(m);
            }
            // Only a current name: an old version (`Name#hash`) is not what the batch means.
            Some(c) if !c.contains('#') => {
                let Some(alang_types::TypeInfo::Data(d)) = env.types.remove(n) else {
                    continue;
                };
                for c in &d.ctors {
                    env.ctors.remove(&c.name);
                }
                // The hashed names are relative to the type's namespace, as `alias` takes them.
                let rel = hashed
                    .data_groups
                    .iter()
                    .find(|g| g.hash == *h)
                    .map(|g| {
                        g.members[*i as usize]
                            .ctors
                            .iter()
                            .map(|c| c.name.clone())
                            .collect()
                    })
                    .unwrap_or_default();
                renamed.insert(n.clone(), c.clone());
                aliases.push((n.clone(), m, rel));
            }
            _ => {
                view.data_names.insert(m, n.clone());
                view.data.insert(n.clone(), m);
                ours.insert(m);
            }
        }
    }
    // A batch type that mentions an aliased one names its canonical type.
    if !renamed.is_empty() {
        for info in env.types.values_mut() {
            if let alang_types::TypeInfo::Data(d) = info {
                for c in &mut d.ctors {
                    c.fields = c.fields.iter().map(|t| rename_cons(t, &renamed)).collect();
                    c.result = c.result.iter().map(|t| rename_cons(t, &renamed)).collect();
                    c.scheme.ty = rename_cons(&c.scheme.ty, &renamed);
                }
            }
        }
    }
    view.env = env;
    for (n, m, ctors) in aliases {
        view.alias(&n, m, &ctors);
    }
}

/// Makes `new` (a batch type, checked into `env`) the name of the type `env` knew as `old`:
/// every mention of `old` becomes `new`, and `old` and its other aliases resolve to `new`.
fn recanonicalize(env: &mut alang_types::Env, old: &str, new: &str) {
    use alang_types::TypeInfo;
    let map: HashMap<String, String> = HashMap::from([(old.to_string(), new.to_string())]);
    for s in env.globals.values_mut() {
        s.ty = rename_cons(&s.ty, &map);
    }
    for info in env.types.values_mut() {
        if let TypeInfo::Data(d) = info {
            for c in &mut d.ctors {
                c.fields = c.fields.iter().map(|t| rename_cons(t, &map)).collect();
                c.result = c.result.iter().map(|t| rename_cons(t, &map)).collect();
                c.scheme.ty = rename_cons(&c.scheme.ty, &map);
            }
        }
    }
    let Some(canonical) = env.types.get(new).cloned() else {
        return;
    };
    for info in env.types.values_mut() {
        if matches!(info, TypeInfo::Data(d) if d.name == old) {
            *info = canonical.clone();
        }
    }
    for (t, _) in env.ctors.values_mut() {
        if t == old {
            *t = new.to_string();
        }
    }
}

/// `t` with the data types named in `map` renamed.
fn rename_cons(t: &alang_types::Ty, map: &HashMap<String, String>) -> alang_types::Ty {
    use alang_types::Ty;
    match t {
        Ty::Con(n, args) => Ty::Con(
            map.get(n).cloned().unwrap_or_else(|| n.clone()),
            args.iter().map(|a| rename_cons(a, map)).collect(),
        ),
        Ty::Fun(a, e, r) => Ty::Fun(
            Box::new(rename_cons(a, map)),
            Box::new(rename_cons(e, map)),
            Box::new(rename_cons(r, map)),
        ),
        Ty::Row(l, u, tail) => Ty::Row(
            *l,
            u.iter()
                .map(|x| alang_types::ULabel {
                    name: x.name.clone(),
                    args: x.args.iter().map(|a| rename_cons(a, map)).collect(),
                })
                .collect(),
            tail.as_ref().map(|t| Box::new(rename_cons(t, map))),
        ),
        other => other.clone(),
    }
}

/// The scheme of `def` (a member of term group `group`), with type variables named `a`, `b`, …
/// and data types named as in the view. Fails if it mentions a data type outside the view.
pub(crate) fn def_scheme(
    def: &HDef,
    group: Hash,
    names: &HashMap<MemberRef, String>,
) -> DbResult<Scheme> {
    let vars = def
        .scheme
        .first_order
        .iter()
        .zip(&def.scheme.sendable)
        .enumerate()
        .map(|(i, (fo, s))| SchemeVar {
            name: letter_name(i),
            first_order: *fo,
            sendable: *s,
        })
        .collect();
    let ty = to_ty(&def.scheme.ty, group, names)?;
    Ok(Scheme {
        vars,
        rows: def.scheme.rows,
        task_rows: def.scheme.task_rows.clone(),
        ty,
    })
}

/// A stored label set (names in canonical order, checked when decoded).
pub(crate) fn labels(names: &[String]) -> DbResult<Labels> {
    names.iter().try_fold(Labels::EMPTY, |acc, n| {
        Labels::from_name(n)
            .map(|l| acc.union(l))
            .ok_or_else(|| internal(format!("unknown effect label {n}")))
    })
}

fn to_ty(t: &HTy, group: Hash, names: &HashMap<MemberRef, String>) -> DbResult<Ty> {
    Ok(match t {
        HTy::Gen(i) => Ty::Gen(*i),
        HTy::RowGen(j) => Ty::RowGen(*j),
        HTy::Fun(a, e, r) => Ty::arrow(
            to_ty(a, group, names)?,
            to_ty(e, group, names)?,
            to_ty(r, group, names)?,
        ),
        // V7: replaced in Task 8 (effect names come from the view).
        HTy::Row(_, user, _) if !user.is_empty() => {
            return Err(internal("a stored row has a user effect label"));
        }
        HTy::Row(ls, _, tail) => {
            let l = labels(ls)?;
            match tail {
                None => Ty::Row(l, Vec::new(), None),
                Some(t) => Ty::open_row(l, to_ty(t, group, names)?),
            }
        }
        HTy::Con(r, args) => {
            let name = match r {
                TyRef::Builtin(n) => n.clone(),
                TyRef::Data { group, index } => names
                    .get(&MemberRef {
                        hash: *group,
                        idx: *index,
                    })
                    .cloned()
                    .ok_or_else(|| internal("reference to a data type outside the view"))?,
                TyRef::Local(i) => names
                    .get(&MemberRef {
                        hash: group,
                        idx: *i,
                    })
                    .cloned()
                    .ok_or_else(|| internal("reference to a data type outside the view"))?,
            };
            Ty::Con(
                name,
                args.iter()
                    .map(|a| to_ty(a, group, names))
                    .collect::<DbResult<Vec<_>>>()?,
            )
        }
    })
}
