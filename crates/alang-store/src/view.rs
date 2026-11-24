//! Reconstructing a checker environment from the stored namespace.

use std::collections::hash_map::Entry;
use std::collections::{BTreeSet, HashMap};

use alang_syntax::{namespace_of, qualify};
use alang_types::{CtorInfo, DataInfo, Env, Labels, Scheme, SchemeVar, Ty, TypeInfo, letter_name};
use rusqlite::Connection;

use crate::batch::Resolve;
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
        Kind::Data => return Err(internal(format!("group {hash} is not a definition group"))),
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
    if let Some((n, _)) = crate::db::names_pointing_to(conn, kind, &m.hash)?
        .into_iter()
        .find(|(_, r)| *r == m)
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
    for (n, m) in &cur_data {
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
                .map(|f| to_ty(f, m.hash, &data_names, None))
                .collect::<DbResult<Vec<_>>>()?;
            let result = c
                .result
                .iter()
                .map(|r| to_ty(r, m.hash, &data_names, None))
                .collect::<DbResult<Vec<_>>>()?;
            let scheme = Scheme {
                vars: (0..c.vars)
                    .map(|v| SchemeVar {
                        name: letter_name(v as usize),
                        first_order: false,
                        sendable: false,
                    })
                    .collect(),
                rows: 0,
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
                ctors,
                first_order: row.first_order,
            }),
        );
    }
    for (n, m) in &cur_terms {
        let def = &term_groups[&m.hash][m.idx as usize];
        env.globals
            .insert(n.clone(), def_scheme(def, m.hash, &data_names)?);
    }
    Ok(View {
        env,
        data: data_names.iter().map(|(m, n)| (n.clone(), *m)).collect(),
        terms: cur_terms.into_iter().collect(),
        data_names,
    })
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
    // Rows are not stored yet: each arrow gets its own quantified row.
    let mut rows = 0;
    let ty = to_ty(&def.scheme.ty, group, names, Some(&mut rows))?;
    Ok(Scheme { vars, rows, ty })
}

/// With `rows`, each arrow gets a fresh `RowGen` (counted up in `rows`); without, arrows are pure
/// (data constructor fields and results).
fn to_ty(
    t: &HTy,
    group: Hash,
    names: &HashMap<MemberRef, String>,
    mut rows: Option<&mut u32>,
) -> DbResult<Ty> {
    Ok(match t {
        HTy::Gen(i) => Ty::Gen(*i),
        HTy::Fun(a, r) => {
            let a = to_ty(a, group, names, rows.as_deref_mut())?;
            let e = match rows.as_deref_mut() {
                Some(k) => {
                    *k += 1;
                    Ty::open_row(Labels::EMPTY, Ty::RowGen(*k - 1))
                }
                None => Ty::pure_row(),
            };
            let r = to_ty(r, group, names, rows)?;
            Ty::arrow(a, e, r)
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
                    .map(|a| to_ty(a, group, names, rows.as_deref_mut()))
                    .collect::<DbResult<Vec<_>>>()?,
            )
        }
    })
}
