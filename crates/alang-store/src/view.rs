//! Reconstructing a checker environment from the stored namespace.

use std::collections::hash_map::Entry;
use std::collections::{BTreeSet, HashMap};

use alang_syntax::{namespace_of, qualify};
use alang_types::{
    CtorInfo, DataInfo, EffectInfo, Env, Labels, OpInfo, Scheme, SchemeVar, Ty, TypeInfo, ULabel,
    letter_name, op_scheme,
};
use rusqlite::Connection;

use crate::batch::{HashedBatch, Resolve};
use crate::db::{DbResult, Kind, MemberRef, internal, member, names};
use crate::decode::{decode_data_group, decode_term_group};
use crate::effect::load_effect;
use crate::hash::Hash;
use crate::hir::*;
use crate::refs::{data_effect_refs, data_refs, effect_refs, ty_effect_refs, ty_refs};

/// The current namespace as the checker sees it.
pub(crate) struct View {
    pub env: Env,
    /// Every type name in `env` (current, or `Name#hash` for unnamed versions) → its member.
    pub data: HashMap<String, MemberRef>,
    /// Current definition names → members.
    pub terms: HashMap<String, MemberRef>,
    /// Each data member in `env` → its name there.
    pub data_names: HashMap<MemberRef, String>,
    /// Every effect name in `env` → its effect (its group; the member is index 0): current
    /// names, aliases included, and `Name#hash` for unnamed versions.
    pub effects: HashMap<String, Hash>,
    /// Each effect in `env` → its canonical name, the one its `EffectInfo` and labels carry.
    pub effect_names: HashMap<Hash, String>,
}

impl Resolve for View {
    fn data(&self, name: &str) -> Option<(Hash, u32)> {
        self.data.get(name).map(|m| (m.hash, m.idx))
    }

    fn term(&self, name: &str) -> Option<(Hash, u32)> {
        self.terms.get(name).map(|m| (m.hash, m.idx))
    }

    fn effect(&self, name: &str) -> Option<Hash> {
        self.effects.get(name).copied()
    }
}

/// The names `to_ty` gives stored references: data members and effects.
#[derive(Clone, Copy)]
pub(crate) struct TyNames<'a> {
    pub data: &'a HashMap<MemberRef, String>,
    pub effects: &'a HashMap<Hash, String>,
}

impl View {
    pub(crate) fn ty_names(&self) -> TyNames<'_> {
        TyNames {
            data: &self.data_names,
            effects: &self.effect_names,
        }
    }
}

/// Where std, when mounted, binds its file effect (V8 Q1).
const STD_FS: &str = "lib.std.fs.Fs";
/// Where std, when mounted, binds the handler that performs `STD_FS` on the real file system.
pub(crate) const EDGE_HANDLER: &str = "lib.std.fs.with-real-fs";

/// Whether the user effect label `label` is std's Fs: the effect bound at `lib.std.fs.Fs`,
/// carried under that name. Both are checked: a user effect with the same operations has the
/// same hash, and is then the canonical name of both, so the name decides.
fn is_std_fs(view: &View, label: &str) -> bool {
    label == STD_FS
        && view
            .effects
            .get(STD_FS)
            .is_some_and(|h| view.effect_names.get(h).is_some_and(|n| n == STD_FS))
}

/// The handler a program edge (an evaluated expression, a built `main`) runs inside when
/// `labels`, the user effects it leaves unhandled, are exactly std's Fs (`is_std_fs`): its full
/// name. `None` when std is not mounted, when `labels` is empty, or when any label is another
/// effect (V8 Q1 = A).
pub(crate) fn edge_handler(view: &View, labels: &[String]) -> Option<String> {
    let only_fs = !labels.is_empty() && labels.iter().all(|l| is_std_fs(view, l));
    (only_fs && view.terms.contains_key(EDGE_HANDLER)).then(|| EDGE_HANDLER.to_string())
}

/// Whether `labels` include std's Fs (`is_std_fs`).
pub(crate) fn leaves_std_fs(view: &View, labels: &[String]) -> bool {
    labels.iter().any(|l| is_std_fs(view, l))
}

pub(crate) fn load_data_group(conn: &Connection, hash: Hash) -> DbResult<Vec<HData>> {
    let (kind, bytes) = load_bytes(conn, hash)?;
    if kind != Kind::Data {
        return Err(internal(format!("group {hash} is not a data group")));
    }
    decode_data_group(&bytes).map_err(|e| internal(e.0))
}

pub(crate) fn load_term_group(conn: &Connection, hash: Hash) -> DbResult<Vec<HDef>> {
    Ok(load_term_group_tagged(conn, hash)?.0)
}

/// `load_term_group`, and whether the group is a requires row's (its bytes start with
/// `REQUIRES_TAG`), from one read of its bytes.
pub(crate) fn load_term_group_tagged(conn: &Connection, hash: Hash) -> DbResult<(Vec<HDef>, bool)> {
    let (kind, bytes) = load_bytes(conn, hash)?;
    let requires = kind == Kind::Spec && bytes.starts_with(crate::requires::REQUIRES_TAG);
    let body = match kind {
        Kind::Term => &bytes[..],
        Kind::Spec | Kind::Law => crate::props::strip_prop_tag(kind, &bytes)
            .ok_or_else(|| internal(format!("group {hash} lacks its property tag")))?,
        Kind::Data | Kind::Assumption | Kind::Effect => {
            return Err(internal(format!("group {hash} is not a definition group")));
        }
    };
    Ok((
        decode_term_group(body).map_err(|e| internal(e.0))?,
        requires,
    ))
}

pub(crate) fn load_bytes(conn: &Connection, hash: Hash) -> DbResult<(Kind, Vec<u8>)> {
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
    if let Some(n) = current_name(conn, kind, m)? {
        return Ok(n);
    }
    unnamed(conn, m)
}

/// The current name `load_view` gives member `m` (the first by rank), if any is bound to it.
pub(crate) fn current_name(
    conn: &Connection,
    kind: Kind,
    m: MemberRef,
) -> DbResult<Option<String>> {
    let mounts = mounts(conn)?;
    let rank = name_rank(&mounts);
    Ok(crate::db::names_pointing_to(conn, kind, &m.hash)?
        .into_iter()
        .filter(|(_, r)| *r == m)
        .min_by_key(|(n, _)| rank(n))
        .map(|(n, _)| n))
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
    let cur_effects: Vec<(String, MemberRef)> = names(conn, Kind::Effect)?
        .into_iter()
        .filter(|(n, _)| !excluded(Kind::Effect, n))
        .collect();

    let mut data_groups: HashMap<Hash, Vec<HData>> = HashMap::new();
    let mut term_groups: HashMap<Hash, Vec<HDef>> = HashMap::new();

    let mut effect_groups: HashMap<Hash, HEffect> = HashMap::new();

    // Every data type and effect reachable from the current names.
    let mut work: Vec<MemberRef> = cur_data.iter().map(|(_, m)| *m).collect();
    let mut effect_work: Vec<Hash> = cur_effects.iter().map(|(_, m)| m.hash).collect();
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
        effect_work.extend(ty_effect_refs(&def.scheme.ty, m.hash));
    }
    let mut closure: BTreeSet<MemberRef> = BTreeSet::new();
    let mut effect_closure: BTreeSet<Hash> = BTreeSet::new();
    loop {
        if let Some(m) = work.pop() {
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
            effect_work.extend(data_effect_refs(d, m.hash));
        } else if let Some(h) = effect_work.pop() {
            if !effect_closure.insert(h) {
                continue;
            }
            let e = load_effect(conn, h)?;
            let refs = effect_refs(&e, h);
            work.extend(refs.members);
            effect_work.extend(refs.effects);
            effect_groups.insert(h, e);
        } else {
            break;
        }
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
    // An effect's canonical name is its first current name by `name_rank`, as for a shared
    // data member (H25): a name outside every library mount, then the smallest. So it doesn't
    // depend on the order names were bound in, and `member_name` picks it too. Its other
    // current names are aliases with the same `EffectInfo`.
    let mut effects_by_rank: Vec<&(String, MemberRef)> = cur_effects.iter().collect();
    effects_by_rank.sort_by_cached_key(|(n, _)| rank(n));
    let mut aliases: HashMap<Hash, Vec<String>> = HashMap::new();
    for (n, m) in effects_by_rank {
        aliases.entry(m.hash).or_default().push(n.clone());
    }
    let mut effect_names: HashMap<Hash, String> = HashMap::new();
    for h in &effect_closure {
        let name = match aliases.get(h).and_then(|ns| ns.first()) {
            Some(n) => n.clone(),
            None => unnamed(conn, MemberRef { hash: *h, idx: 0 })?,
        };
        effect_names.insert(*h, name);
    }
    let tn = TyNames {
        data: &data_names,
        effects: &effect_names,
    };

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
                .map(|f| to_ty(f, m.hash, tn))
                .collect::<DbResult<Vec<_>>>()?;
            let result = c
                .result
                .iter()
                .map(|r| to_ty(r, m.hash, tn))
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
        // Via names are stored relative to the type's namespace (A1).
        let via = |rel: &Option<String>| rel.as_deref().map(|r| qualify(namespace_of(&name), r));
        let (generate_via, canonical_via) =
            (via(&d.options.generate_via), via(&d.options.canonical_via));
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
                opaque: d.options.opaque,
                generate_via,
                canonical_via,
                // Derived below, once the globals are loaded.
                via_ctor: None,
            }),
        );
    }
    let mut effects: HashMap<String, Hash> = HashMap::new();
    for h in &effect_closure {
        let info = effect_info(&effect_groups[h], *h, &effect_names[h], tn)?;
        let names: Vec<String> = match aliases.get(h) {
            Some(ns) => ns.clone(),
            None => vec![info.name.clone()],
        };
        // Every name of the effect (the canonical one first) maps to the one `EffectInfo`, and
        // its operations, under each name's namespace, to the canonical effect (H25).
        for n in names {
            let op_name = ctor_namer(&n);
            for (i, o) in effect_groups[h].ops.iter().enumerate() {
                env.ops.insert(op_name(&o.name), (info.name.clone(), i));
            }
            drop(op_name);
            effects.insert(n.clone(), *h);
            env.effect_decls.insert(n, info.clone());
        }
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
        env.globals.insert(n.clone(), def_scheme(def, m.hash, tn)?);
        let effects = labels(&def.effects)?;
        if !effects.is_empty() {
            env.effects.insert(n.clone(), effects);
        }
        if reads_function(&env, def, m.hash, tn)? {
            env.heap_readers.insert(n.clone());
        }
    }
    // An assumption that applies removes `div` from its term's rows (plan A11), and from what
    // evaluating it does; the stored type and hash are unchanged.
    for name in crate::assume::active(conn)? {
        env.assume_total(&name);
    }
    // Generation's pseudo-constructors come from the via functions' schemes (A2).
    alang_types::attach_via_ctors(&mut env);
    let mut view = View {
        env,
        data: data_names.iter().map(|(m, n)| (n.clone(), *m)).collect(),
        terms: cur_terms.into_iter().collect(),
        data_names,
        effects,
        effect_names,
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

/// The checker's view of the stored effect `e` (group `group`), named `name`: its operations
/// are named in `name`'s namespace, with H5's schemes.
fn effect_info(e: &HEffect, group: Hash, name: &str, names: TyNames) -> DbResult<EffectInfo> {
    let params: Vec<String> = (0..e.params).map(|i| letter_name(i as usize)).collect();
    let op_name = ctor_namer(name);
    let mut ops = Vec::new();
    for o in &e.ops {
        let ps = o
            .params
            .iter()
            .map(|t| to_ty(t, group, names))
            .collect::<DbResult<Vec<_>>>()?;
        let result = to_ty(&o.result, group, names)?;
        ops.push(OpInfo {
            name: op_name(&o.name),
            scheme: op_scheme(name, &params, &ps, &result),
            params: ps,
            result,
        });
    }
    Ok(EffectInfo {
        name: name.to_string(),
        params,
        ops,
    })
}

/// The scheme of `def` (a member of term group `group`), with type variables named `a`, `b`, …
/// and data types named as in the view. Fails if it mentions a data type outside the view.
pub(crate) fn def_scheme(def: &HDef, group: Hash, names: TyNames) -> DbResult<Scheme> {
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

/// Whether `def`'s body itself reads a value that may be a function out of mutable or shared
/// storage (`alang_types::reads_function`), as checking it decides (`Env::heap_readers`).
fn reads_function(env: &Env, def: &HDef, group: Hash, names: TyNames) -> DbResult<bool> {
    for e in def.body.preorder() {
        if let HCore::Builtin { name, inst } = e
            && let Some(i) = alang_types::heap_read_elem(env, name)
        {
            let Some(t) = inst.get(i) else {
                return Ok(true);
            };
            if alang_types::may_be_function(env, &to_ty(t, group, names)?) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn to_ty(t: &HTy, group: Hash, names: TyNames) -> DbResult<Ty> {
    Ok(match t {
        HTy::Gen(i) => Ty::Gen(*i),
        HTy::RowGen(j) => Ty::RowGen(*j),
        HTy::Fun(a, e, r) => Ty::arrow(
            to_ty(a, group, names)?,
            to_ty(e, group, names)?,
            to_ty(r, group, names)?,
        ),
        HTy::Row(ls, user, tail) => {
            let l = labels(ls)?;
            // Stored labels are sorted by hash; the checker's by name. Distinct hashes have
            // distinct names in the view, so no two collide.
            let mut user =
                user.iter()
                    .map(|u| {
                        let name =
                            names.effects.get(&u.effect).cloned().ok_or_else(|| {
                                internal("reference to an effect outside the view")
                            })?;
                        let args = u
                            .args
                            .iter()
                            .map(|a| to_ty(a, group, names))
                            .collect::<DbResult<Vec<_>>>()?;
                        Ok(ULabel { name, args })
                    })
                    .collect::<DbResult<Vec<_>>>()?;
            user.sort_by(|a, b| a.name.cmp(&b.name));
            match tail {
                None => Ty::Row(l, user, None),
                Some(t) => Ty::open_row_with(l, user, to_ty(t, group, names)?),
            }
        }
        HTy::Con(r, args) => {
            let name = match r {
                TyRef::Builtin(n) => n.clone(),
                TyRef::Data { group, index } => names
                    .data
                    .get(&MemberRef {
                        hash: *group,
                        idx: *index,
                    })
                    .cloned()
                    .ok_or_else(|| internal("reference to a data type outside the view"))?,
                TyRef::Local(i) => names
                    .data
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
