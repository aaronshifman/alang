//! The codebase: a SQLite file of content-addressed definitions with a mutable namespace.

use std::collections::{HashMap, HashSet, VecDeque};
use std::path::Path;
use std::time::Duration;

use alang_syntax::{
    AssumeDecl, AstPath, CtorDecl, Diagnostic, Directives, Form, TopLevel, Type as SType,
    is_ctor_name, is_valid_symbol, is_var_name, last_segment, namespace_of, parse_batch,
    parse_forms, parse_program, parse_type, prop_name, segments,
};
use alang_types::{
    BUILTIN_TYPES, Checked, Env, Tvs, Ty, VarKind, check_program, convert_type, type_text,
    var_kinds,
};
use rusqlite::Connection;

use crate::batch::{HashError, HashedBatch, hash_batch};
use crate::context::EvalContext;
use crate::db::*;
use crate::decode::{decode_data_group, decode_term_group};
use crate::hash::Hash;
use crate::hir::{HData, HDef};
use crate::libs::{all_libs, refuse_mount_overlap, refuse_read_only, refuse_read_only_in};
use crate::locks::{
    lock_source, refuse_locked_changes, refuse_locked_drops, refuse_locked_rename, rename_lock,
    set_lock_source,
};
use crate::notes;
use crate::props::{
    bind_prop, check_prop_names, check_updated_rows, prepare_props, prop_part, shown_prop_type,
    spec_display, spec_rows, spec_target, store_prop, stored_prop_form,
};
use crate::refs::{data_refs, erase_rows, normalize_data, normalize_scheme, term_refs};
use crate::rename::{rename_in_prop, rename_term, rename_type};
use crate::resolve::{Resolver, Scope, binder_names, display_source, qualify_binders, reserved};
use crate::suggest_name;
use crate::view::{
    View, def_scheme, load_data_group, load_term_group, load_view, member_name, unnamed,
};
use crate::walk::{Site, map_form, map_top};

pub struct Codebase {
    pub(crate) conn: Connection,
    /// Import mode (plan A12): see [`Codebase::set_lenient_import`].
    pub(crate) lenient: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Item {
    pub kind: Kind,
    /// The current name, or `Name#hash` for an unnamed member.
    pub name: String,
    pub hash: Hash,
    pub idx: u32,
    /// The definition's canonical type, or the data type's head (`(List a)`). Empty when unknown
    /// (an unnamed definition).
    pub type_text: String,
    /// How many notes the current name has (0 for an unnamed member).
    pub notes: u32,
    /// The ids of the notes that matched, for `find_notes`; empty otherwise.
    pub matched_notes: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Defined {
    pub items: Vec<Item>,
    /// The `refines` laws this bound, with their mapped positions.
    pub refines: Vec<Refinement>,
}

/// A `refines` law a mutation bound, with the positions its `via` maps (`argument N`, `result`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refinement {
    pub law: String,
    pub mapped: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Moved {
    pub kind: Kind,
    pub name: String,
    pub old: Option<MemberRef>,
    pub new: MemberRef,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TodoItem {
    pub kind: Kind,
    pub name: String,
    pub reason: String,
}

/// The outcome of an update. A name can appear in both `moved` and `todo`: it moved (its entry
/// in `moved` runs from its first to its last new version), and it still needs work against the
/// newest definitions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Updated {
    pub moved: Vec<Moved>,
    pub todo: Vec<TodoItem>,
    /// The `refines` law this bound, if the update replaced one.
    pub refines: Vec<Refinement>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Viewed {
    pub item: Item,
    pub source: String,
    /// A summary of the current name's notes, if it has any. The text is never included.
    pub notes: Option<crate::notes::NoteSummary>,
    /// For a current definition with a spec, the spec as `spec_source` shows it.
    pub spec: Option<String>,
}

/// A current name and the source of the form bound to it, as `view` shows it: short names under
/// a `(namespace …)` header for a namespaced name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Source {
    pub kind: Kind,
    pub name: String,
    pub source: String,
}

type Res<T> = Result<T, Vec<Diagnostic>>;

fn one(d: Diagnostic) -> Vec<Diagnostic> {
    vec![d]
}

pub(crate) fn kind_of(f: &TopLevel) -> Kind {
    match f {
        TopLevel::Data(_) => Kind::Data,
        TopLevel::Def(_) => Kind::Term,
    }
}

fn hash_error(e: HashError) -> Diagnostic {
    internal(format!("{e:?}"))
}

fn data_head(name: &str, params: usize) -> String {
    if params == 0 {
        name.to_string()
    } else {
        let ps: Vec<String> = (0..params).map(alang_types::letter_name).collect();
        format!("({name} {})", ps.join(" "))
    }
}

/// A checked and hashed batch, not yet stored.
pub(crate) struct Prepared {
    pub forms: Vec<TopLevel>,
    pub checked: Checked,
    pub batch: HashedBatch,
}

impl Prepared {
    pub fn new_ref(&self, kind: Kind, name: &str) -> MemberRef {
        let names = match kind {
            Kind::Data => &self.batch.data_names,
            Kind::Term | Kind::Spec | Kind::Law | Kind::Assumption => &self.batch.term_names,
        };
        let (_, hash, idx) = names
            .iter()
            .find(|(n, ..)| n == name)
            .expect("the batch defines this name");
        MemberRef {
            hash: *hash,
            idx: *idx,
        }
    }

    /// The canonical source of the form defining `name`.
    fn source_of(&self, name: &str) -> String {
        self.forms
            .iter()
            .find(|f| f.name() == name)
            .map(|f| f.to_sexpr().to_string())
            .expect("source_of: the batch has a form defining this name")
    }

    fn items(&self) -> Vec<Item> {
        let data = self.batch.data_names.iter().map(|(n, h, i)| Item {
            kind: Kind::Data,
            name: n.clone(),
            hash: *h,
            idx: *i,
            type_text: data_head(n, self.checked.env.data(n).map_or(0, |d| d.params.len())),
            notes: 0,
            matched_notes: Vec::new(),
        });
        let terms = self.batch.term_names.iter().map(|(n, h, i)| Item {
            kind: Kind::Term,
            name: n.clone(),
            hash: *h,
            idx: *i,
            // The environment's scheme: an assumption in the batch applies to it (plan A11).
            type_text: self
                .checked
                .env
                .globals
                .get(n)
                .map(|s| type_text(&s.to_surface()))
                .unwrap_or_default(),
            notes: 0,
            matched_notes: Vec::new(),
        });
        data.chain(terms).collect()
    }
}

/// Checks and hashes `forms` against the current namespace minus the names they define.
pub(crate) fn prepare(conn: &Connection, forms: Vec<TopLevel>) -> Res<Prepared> {
    prepare_assuming(conn, forms, &[])
}

/// `prepare`, with the definitions `assumed` (in the batch or stored) taken to terminate, as
/// the batch's `(assume-total …)` forms say (plan A11).
fn prepare_assuming(conn: &Connection, forms: Vec<TopLevel>, assumed: &[String]) -> Res<Prepared> {
    let exclude: Vec<(Kind, String)> = forms
        .iter()
        .map(|f| (kind_of(f), f.name().to_string()))
        .collect();
    let mut view = load_view(conn, &exclude).map_err(one)?;
    view.env.assumed = assumed.iter().cloned().collect();
    // Data types first, then the code against them, so a batch type that is structurally one
    // already stored (or another of the batch) is that type (`share_data`). If the data types
    // alone do not check, the whole batch is checked at once, for the usual diagnostics.
    let (data, code): (Vec<TopLevel>, Vec<TopLevel>) = forms
        .iter()
        .cloned()
        .partition(|f| matches!(f, TopLevel::Data(_)));
    let staged = match check_program(&view.env, &data) {
        Ok(cd) => hash_batch(&cd, &data, &view).ok().map(|hd| (cd, hd)),
        Err(_) => None,
    };
    let Some((checked_data, hashed_data)) = staged else {
        let checked = check_program(&view.env, &forms)?;
        let batch = hash_batch(&checked, &forms, &view).map_err(|e| one(hash_error(e)))?;
        return Ok(Prepared {
            forms,
            checked,
            batch,
        });
    };
    let mounts = crate::view::mounts(conn).map_err(one)?;
    share_data(&mut view, checked_data.env, &hashed_data, &mounts);
    let checked = check_program(&view.env, &code)?;
    let mut batch = hash_batch(&checked, &code, &view).map_err(|e| one(hash_error(e)))?;
    batch.data_names = hashed_data.data_names;
    batch.data_groups = hashed_data.data_groups;
    Ok(Prepared {
        forms,
        checked,
        batch,
    })
}

/// Puts a batch's checked data types (`env`, hashed as `hashed`) into `view` as if stored.
/// Structurally identical data types share a member (names are not hashed), so a batch type
/// whose member the view already knows by a current name, or that another batch type with a
/// preferred name (`view::name_rank`) shares, becomes an alias of that type, as `load_view`
/// does for stored names: the batch's code then has the very type its other users have.
fn share_data(view: &mut View, mut env: alang_types::Env, hashed: &HashedBatch, mounts: &[String]) {
    let rank = crate::view::name_rank(mounts);
    let mut names: Vec<&(String, Hash, u32)> = hashed.data_names.iter().collect();
    names.sort_by_key(|(n, ..)| rank(n));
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
                let ctors: Vec<String> = d.ctors.iter().map(|c| c.name.clone()).collect();
                for c in &ctors {
                    env.ctors.remove(c);
                }
                // `alias` qualifies constructor names relative to the type's namespace.
                let ns = alang_syntax::namespace_of(n);
                let rel = ctors
                    .iter()
                    .map(
                        |c| match c.strip_prefix(ns).and_then(|r| r.strip_prefix('.')) {
                            Some(r) if !ns.is_empty() => r.to_string(),
                            _ => c.clone(),
                        },
                    )
                    .collect();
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
        Ty::Row(l, tail) => Ty::Row(*l, tail.as_ref().map(|t| Box::new(rename_cons(t, map)))),
        other => other.clone(),
    }
}

/// Fails with `store.too_deep` (or `internal`, for any other decoding failure) unless every
/// group in `p` that is not stored yet decodes, so nothing that cannot be loaded back is ever
/// stored. Source nesting is bounded by the parser, but inferred types are not.
fn check_decodes(conn: &Connection, p: &Prepared) -> DbResult<()> {
    let mut errs = Vec::new();
    for g in &p.batch.data_groups {
        if group(conn, &g.hash)?.is_none() {
            errs.extend(decode_data_group(&g.bytes).err());
        }
    }
    for g in &p.batch.term_groups {
        if group(conn, &g.hash)?.is_none() {
            errs.extend(decode_term_group(&g.bytes).err());
        }
    }
    if let Some(e) = errs.into_iter().next() {
        if e.0 == "nesting too deep" {
            let names: Vec<&str> = p.forms.iter().map(|f| f.name()).collect();
            let root = names.first().copied().unwrap_or("");
            return Err(Diagnostic::new(
                "store.too_deep",
                format!(
                    "{} would be nested too deeply to store (types included)",
                    names
                        .iter()
                        .map(|n| format!("`{n}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            )
            .at_path(&AstPath::root(root))
            .hint("its inferred type or body nests past the store's limit; split it up or annotate a smaller type"));
        }
        return Err(internal(format!("a new group does not decode: {}", e.0)));
    }
    Ok(())
}

/// Stores a prepared batch's groups, members and dependencies (names are bound separately).
pub(crate) fn store(conn: &Connection, p: &Prepared) -> DbResult<()> {
    check_decodes(conn, p)?;
    for g in &p.batch.data_groups {
        insert_group(conn, Kind::Data, &g.hash, &g.bytes)?;
    }
    for g in &p.batch.term_groups {
        insert_group(conn, Kind::Term, &g.hash, &g.bytes)?;
    }
    for (name, h, i) in &p.batch.data_names {
        let m = MemberRef { hash: *h, idx: *i };
        let fo = p.checked.env.data(name).is_some_and(|d| d.first_order);
        insert_member(
            conn,
            m,
            &MemberRow {
                kind: Kind::Data,
                display_name: name.clone(),
                source: p.source_of(name),
                first_order: fo,
            },
        )?;
        let g = p
            .batch
            .data_groups
            .iter()
            .find(|g| g.hash == *h)
            .expect("group is in the batch");
        for r in data_refs(&g.members[*i as usize], *h) {
            if r != m {
                insert_dep(conn, m, r)?;
            }
        }
    }
    for (name, h, i) in &p.batch.term_names {
        let m = MemberRef { hash: *h, idx: *i };
        insert_member(
            conn,
            m,
            &MemberRow {
                kind: Kind::Term,
                display_name: name.clone(),
                source: p.source_of(name),
                first_order: false,
            },
        )?;
        let g = p
            .batch
            .term_groups
            .iter()
            .find(|g| g.hash == *h)
            .expect("group is in the batch");
        for r in term_refs(&g.members[*i as usize], *h) {
            if r != m {
                insert_dep(conn, m, r)?;
            }
        }
    }
    Ok(())
}

/// Points every name the batch defines at its new member, clearing its todo entry.
///
/// A name that already points at its new member with the same source is a no-op: its todo entry
/// is still cleared, but nothing is logged and no `Moved` is reported for it. Propagation
/// relies on this to tell real moves from re-checks that changed nothing.
pub(crate) fn bind(conn: &Connection, p: &Prepared, cause: &str) -> DbResult<Vec<Moved>> {
    let mut out = Vec::new();
    let all = p
        .batch
        .data_names
        .iter()
        .map(|n| (Kind::Data, n))
        .chain(p.batch.term_names.iter().map(|n| (Kind::Term, n)));
    for (kind, (name, h, i)) in all {
        let new = MemberRef { hash: *h, idx: *i };
        let old = get_name(conn, kind, name)?;
        let source = p.source_of(name);
        clear_todo(conn, kind, name)?;
        if old == Some(new) && name_source(conn, kind, name)?.as_deref() == Some(source.as_str()) {
            continue;
        }
        set_name(conn, kind, name, Some((new, &source)), cause)?;
        out.push(Moved {
            kind,
            name: name.clone(),
            old,
            new,
        });
    }
    Ok(out)
}

/// Rejects binder names containing `#`, which is reserved for the `Name#hash` display names of
/// old versions.
fn check_binders(forms: &[TopLevel]) -> Res<()> {
    let mut errs = Vec::new();
    for f in forms {
        let mut names = vec![f.name()];
        if let TopLevel::Data(d) = f {
            names.extend(d.ctors.iter().map(|c| match c {
                CtorDecl::Plain { name, .. } | CtorDecl::Gadt { name, .. } => name.as_str(),
            }));
        }
        for n in names.into_iter().filter(|n| n.contains('#')) {
            errs.push(hash_in_name(n, f.name()));
        }
    }
    if errs.is_empty() { Ok(()) } else { Err(errs) }
}

fn hash_in_name(name: &str, root: &str) -> Diagnostic {
    Diagnostic::new(
        "store.invalid_name",
        format!("`{name}` may not contain `#`"),
    )
    .at_path(&AstPath::root(root))
    .hint("`#` is reserved for old versions, which are shown as `Name#hash`")
}

pub(crate) fn not_found(conn: &Connection, name: &str) -> Diagnostic {
    let d = Diagnostic::new("store.not_found", format!("nothing is named `{name}`"))
        .at_path(&AstPath::root(name));
    match suggest_name(conn, name) {
        Some(h) => d.hint(h),
        None => d,
    }
}

/// The stored form currently bound to `(kind, name)`, parsed from that name's own source.
pub(crate) fn stored_form(conn: &Connection, kind: Kind, name: &str) -> DbResult<TopLevel> {
    let src = name_source(conn, kind, name)?
        .ok_or_else(|| internal(format!("`{name}` has no source")))?;
    let forms = parse_program(&src)
        .map_err(|ds| internal(format!("stored source does not parse: {ds:?}")))?;
    forms
        .into_iter()
        .next()
        .ok_or_else(|| internal("empty stored source"))
}

/// The current `(kind, name)` as `view` and export show it (namespaces spec §4 "Printing"): a
/// `(namespace …)` header and short names, resolved against `scope`. A spec row `target/prop`
/// shows its one property, under its target's namespace.
fn display_form(conn: &Connection, scope: &Scope, kind: Kind, name: &str) -> DbResult<String> {
    Ok(match kind {
        Kind::Data | Kind::Term => {
            display_source(scope, name, &Form::Top(stored_form(conn, kind, name)?))
        }
        Kind::Spec => display_source(
            scope,
            spec_target(name),
            &stored_prop_form(conn, kind, name)?,
        ),
        Kind::Law | Kind::Assumption => {
            display_source(scope, name, &stored_prop_form(conn, kind, name)?)
        }
    })
}

/// Parses `sources`, puts each one's binders in its namespace, and resolves the names they
/// mention against the current names and each other's (namespaces spec §4).
fn resolve_sources(conn: &Connection, sources: &[&str]) -> Res<Vec<Form>> {
    let mut batches = Vec::new();
    let mut errs = Vec::new();
    for (i, s) in sources.iter().enumerate() {
        match parse_batch(s) {
            Ok(b) => {
                let ns = b.directives.namespace.clone().unwrap_or_default();
                match qualify_binders(&ns, b.forms) {
                    Ok(forms) => batches.push((i, b.directives, forms)),
                    Err(ds) => errs.extend(ds),
                }
            }
            Err(ds) => errs.extend(ds),
        }
    }
    if !errs.is_empty() {
        return Err(errs);
    }
    let mut scope = Scope::from_env(&load_view(conn, &[]).map_err(one)?.env);
    for (_, _, forms) in &batches {
        for (k, n) in binder_names(forms) {
            scope.add(k, n);
        }
    }
    let mut out = Vec::new();
    for (i, d, forms) in batches {
        // A directive error has no path of its own: name the source it came from.
        let r = Resolver::new(&scope, &d).map_err(|ds| {
            let at = AstPath::root(format!("source[{i}]"));
            ds.into_iter()
                .map(|e| if e.path.is_none() { e.at_path(&at) } else { e })
                .collect::<Vec<_>>()
        });
        match r.and_then(|r| r.resolve_refs(forms)) {
            Ok(f) => out.extend(f),
            Err(ds) => errs.extend(ds),
        }
    }
    if errs.is_empty() { Ok(out) } else { Err(errs) }
}

/// Parses an `update`'s source and resolves it in `name`'s namespace. The form may name `name`
/// in full (with no `namespace` directive) or relative to that namespace.
fn resolve_update(conn: &Connection, name: &str, source: &str) -> Res<Form> {
    let b = parse_batch(source)?;
    let ns = namespace_of(name);
    if let Some(d) = &b.directives.namespace
        && d != ns
    {
        let home = if ns.is_empty() {
            "the root namespace".to_string()
        } else {
            format!("namespace `{ns}`")
        };
        return Err(one(Diagnostic::new(
            "resolve.namespace_mismatch",
            format!("`{name}` is in {home}, not `{d}`"),
        )
        .at_path(&AstPath::root(name))
        .hint(
            "drop the `namespace` directive: an update is resolved in its name's namespace",
        )));
    }
    let code: Vec<TopLevel> = b
        .forms
        .iter()
        .filter_map(|f| match f {
            Form::Top(t) => Some(t.clone()),
            _ => None,
        })
        .collect();
    check_binders(&code)?;
    let form = match b.forms.as_slice() {
        [f] => f.clone(),
        _ => {
            return Err(one(Diagnostic::new(
                "store.update_one_form",
                "update takes exactly one data type, definition, spec or law",
            )
            .at_path(&AstPath::root(name))));
        }
    };
    let binder_ns = if b.directives.namespace.is_none() && form.name() == name {
        ""
    } else {
        ns
    };
    let form = qualify_binders(binder_ns, vec![form])?.remove(0);
    let mut scope = Scope::from_env(&load_view(conn, &[]).map_err(one)?.env);
    for (k, n) in binder_names(std::slice::from_ref(&form)) {
        scope.add(k, n);
    }
    let d = Directives {
        namespace: (!ns.is_empty()).then(|| ns.to_string()),
        uses: b.directives.uses,
    };
    Ok(Resolver::new(&scope, &d)?
        .resolve_refs(vec![form])?
        .remove(0))
}

/// `map` with every target followed through the map to its final version (a member can move more
/// than once in one update). The number of steps is bounded, so a cycle cannot loop forever.
fn resolve(map: &HashMap<MemberRef, MemberRef>) -> HashMap<MemberRef, MemberRef> {
    map.iter()
        .map(|(k, v)| {
            let mut t = *v;
            for _ in 0..map.len() {
                match map.get(&t) {
                    Some(n) if *n != t => t = *n,
                    _ => break,
                }
            }
            (*k, t)
        })
        .collect()
}

/// Whether `name`'s new version in `p` has the same type modulo effect rows (plan A13), or the
/// same data definition exactly, as its old version, once old references are mapped to new
/// ones. A term whose type changes only in its rows moves with the update.
fn same_type(
    conn: &Connection,
    p: &Prepared,
    kind: Kind,
    name: &str,
    old: MemberRef,
    map: &HashMap<MemberRef, MemberRef>,
) -> DbResult<bool> {
    let map = &resolve(map);
    let new = p.new_ref(kind, name);
    Ok(match kind {
        Kind::Data => {
            let o = load_data_group(conn, old.hash)?;
            let g = p
                .batch
                .data_groups
                .iter()
                .find(|g| g.hash == new.hash)
                .expect("group is in the batch");
            normalize_data(&o[old.idx as usize], old.hash, map)
                == normalize_data(&g.members[new.idx as usize], new.hash, map)
        }
        Kind::Term | Kind::Spec | Kind::Law | Kind::Assumption => {
            let o = load_term_group(conn, old.hash)?;
            let g = p
                .batch
                .term_groups
                .iter()
                .find(|g| g.hash == new.hash)
                .expect("group is in the batch");
            erase_rows(&normalize_scheme(
                &o[old.idx as usize].scheme,
                old.hash,
                map,
            )) == erase_rows(&normalize_scheme(
                &g.members[new.idx as usize].scheme,
                new.hash,
                map,
            ))
        }
    })
}

fn describe(ds: &[Diagnostic]) -> String {
    ds.first()
        .map(|d| format!("{}: {}", d.code, d.message))
        .unwrap_or_else(|| "it no longer checks".into())
}

/// Records `reason` for every name in `names`, replacing any earlier entry for the same name.
pub(crate) fn add_todo(
    conn: &Connection,
    todo: &mut Vec<TodoItem>,
    kind: Kind,
    names: &[(String, MemberRef)],
    reason: &str,
) -> DbResult<()> {
    for (n, _) in names {
        set_todo(conn, kind, n, reason)?;
        todo.retain(|t| !(t.kind == kind && &t.name == n));
        todo.push(TodoItem {
            kind,
            name: n.clone(),
            reason: reason.to_string(),
        });
    }
    Ok(())
}

/// The members `p`'s groups refer to outside themselves.
fn batch_refs(p: &Prepared) -> Vec<MemberRef> {
    let mut out = Vec::new();
    for g in &p.batch.data_groups {
        for m in &g.members {
            out.extend(data_refs(m, g.hash));
        }
    }
    for g in &p.batch.term_groups {
        for m in &g.members {
            out.extend(term_refs(m, g.hash));
        }
    }
    let own: HashSet<Hash> = p
        .batch
        .data_groups
        .iter()
        .map(|g| g.hash)
        .chain(p.batch.term_groups.iter().map(|g| g.hash))
        .collect();
    out.retain(|m| !own.contains(&m.hash));
    out
}

/// When the new version `p` of a group whose current members are `old` would depend, through the
/// stored dependencies of its references, on one of those `old` members, the name it would
/// depend on them through: its current name, or `Name#hash` for an old version. Such a move would
/// close a cycle through stale versions that the hash graph cannot see, so propagation must not
/// make it.
fn stale_cycle(conn: &Connection, p: &Prepared, old: &[MemberRef]) -> DbResult<Option<String>> {
    let mut seen = HashSet::new();
    for start in batch_refs(p) {
        let mut stack = vec![start];
        let mut hit = false;
        while let Some(m) = stack.pop() {
            if old.contains(&m) {
                hit = true;
                break;
            }
            if seen.insert(m) {
                stack.extend(dependencies(conn, m)?);
            }
        }
        if hit {
            let Some(row) = member(conn, start)? else {
                return Ok(Some(unnamed(conn, start)?));
            };
            let name = names_pointing_to(conn, row.kind, &start.hash)?
                .into_iter()
                .find(|(_, r)| *r == start)
                .map(|(n, _)| n);
            return Ok(Some(match name {
                Some(n) => n,
                None => unnamed(conn, start)?,
            }));
        }
    }
    Ok(None)
}

/// The most group moves one propagation may make before it is taken to be looping.
pub(crate) fn move_cap(conn: &Connection) -> DbResult<usize> {
    let n = names(conn, Kind::Data)?.len() + names(conn, Kind::Term)?.len();
    Ok(10 * n + 100)
}

fn update_cycle(counts: &HashMap<(Kind, String), usize>) -> Diagnostic {
    let mut most: Vec<(&(Kind, String), &usize)> = counts.iter().collect();
    most.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.1.cmp(&b.0.1)));
    let names: Vec<String> = most
        .iter()
        .take(5)
        .map(|((_, n), c)| match c {
            1 => format!("`{n}` (once)"),
            c => format!("`{n}` ({c} times)"),
        })
        .collect();
    Diagnostic::new(
        "store.update_cycle",
        format!(
            "the update kept moving the same names and was stopped: {}",
            names.join(", ")
        ),
    )
    .hint("nothing was changed; these names likely depend on each other through old versions, so update them first")
}

/// Re-checks the current dependents of every moved member, one dependent group at a time, until
/// nothing more moves. A group is re-checked every time one of its dependencies moves, so the
/// outcome does not depend on the order of the re-checks. This terminates because the current
/// names form an acyclic graph of groups (`update` absorbs any cycle it would close).
///
/// Groups in todo that use a moved member's *new* version are re-checked too: when an update is
/// reverted, the dependents it broke point at the version that is current again, and leave todo
/// if they check.
///
/// A group whose new version would depend on its own current version (through old versions of
/// other names, which the hash graph does not see as a cycle) is not moved but goes to todo. As
/// a backstop, more than `cap` group moves fail with `store.update_cycle`.
///
/// Names under a mount in `frozen` are never re-checked, moved or sent to todo (libraries plan
/// D8): library code is read-only, and groups are shared by hash, so a library's group can also
/// be bound to user names or to another mount's names. Only the other names of such a group are
/// re-checked.
pub(crate) fn propagate(
    conn: &Connection,
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
    cap: usize,
    frozen: &[String],
) -> DbResult<()> {
    let map: HashMap<MemberRef, MemberRef> = moved
        .iter()
        .filter_map(|m| m.old.filter(|o| *o != m.new).map(|o| (o, m.new)))
        .collect();
    let work = map
        .iter()
        .flat_map(|(o, n)| [(*o, false), (*n, true)])
        .collect();
    propagate_from(conn, work, map, moved, todo, cap, frozen)
}

/// Re-checks the current dependents of `seeds`, which did not move themselves: an assumption
/// about them was added or removed, so their callers' rows may change (plan A11).
pub(crate) fn recheck_dependents(
    conn: &Connection,
    seeds: &[MemberRef],
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
) -> DbResult<()> {
    let frozen: Vec<String> = all_libs(conn)?.into_iter().map(|l| l.mount).collect();
    let work = seeds.iter().map(|m| (*m, false)).collect();
    propagate_from(
        conn,
        work,
        HashMap::new(),
        moved,
        todo,
        move_cap(conn)?,
        &frozen,
    )
}

/// `propagate` from a work list of `(member, whether only its dependents in todo are
/// re-checked)`, with `map` from old members to the new members that replace them.
fn propagate_from(
    conn: &Connection,
    mut work: VecDeque<(MemberRef, bool)>,
    mut map: HashMap<MemberRef, MemberRef>,
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
    cap: usize,
    frozen: &[String],
) -> DbResult<()> {
    let mut moves = 0usize;
    let mut counts: HashMap<(Kind, String), usize> = HashMap::new();
    while let Some((changed, todo_only)) = work.pop_front() {
        for dep in dependents(conn, changed)? {
            // Property groups are tagged apart from code (`prop_tag`), so a member's row kind
            // is the kind of every name bound to its group.
            let Some(row) = member(conn, dep)? else {
                continue;
            };
            let kind = row.kind;
            let mut group_names = names_pointing_to(conn, kind, &dep.hash)?;
            group_names.retain(|(n, _)| !frozen.iter().any(|m| crate::libs::under(m, n)));
            if group_names.is_empty() {
                continue;
            }
            if todo_only {
                let mut any = false;
                for (n, _) in &group_names {
                    any |= in_todo(conn, kind, n)?;
                }
                if !any {
                    continue;
                }
            }
            if kind == Kind::Assumption {
                for (n, m) in &group_names {
                    let target = crate::assume::target(conn, *m)?;
                    if get_name(conn, Kind::Term, n)? == Some(target) {
                        // Applying again (its term was reverted): its term's dependents may
                        // have been re-checked without it, so re-check them once more.
                        if in_todo(conn, Kind::Assumption, n)? {
                            clear_todo(conn, Kind::Assumption, n)?;
                            todo.retain(|t| !(t.kind == Kind::Assumption && &t.name == n));
                            work.push_back((target, false));
                        }
                    } else {
                        let reason = crate::assume::stale_reason(n);
                        add_todo(conn, todo, kind, &[(n.clone(), *m)], &reason)?;
                    }
                }
                continue;
            }
            if kind.is_prop() {
                recheck_props(conn, kind, &group_names, moved, todo)?;
                continue;
            }
            let forms = group_names
                .iter()
                .map(|(n, _)| stored_form(conn, kind, n))
                .collect::<DbResult<Vec<_>>>()?;
            match prepare(conn, forms) {
                Err(ds) => {
                    if let Some(d) = ds.iter().find(|d| d.code == "internal") {
                        return Err(d.clone());
                    }
                    add_todo(conn, todo, kind, &group_names, &describe(&ds))?;
                }
                Ok(p) => {
                    let old: Vec<MemberRef> = group_names.iter().map(|(_, m)| *m).collect();
                    if let Some(through) = stale_cycle(conn, &p, &old)? {
                        let reason = format!(
                            "updating it would make it depend on its own previous version (a cycle through `{through}`)"
                        );
                        add_todo(conn, todo, kind, &group_names, &reason)?;
                        continue;
                    }
                    let mut pending = map.clone();
                    for (n, old_m) in &group_names {
                        pending.insert(*old_m, p.new_ref(kind, n));
                    }
                    let mut unchanged = true;
                    for (n, old_m) in &group_names {
                        unchanged &= same_type(conn, &p, kind, n, *old_m, &pending)?;
                    }
                    if unchanged {
                        store(conn, &p)?;
                        // `bind` clears the todo rows of every name it binds.
                        let bound = bind(conn, &p, "propagate")?;
                        todo.retain(|t| {
                            !(t.kind == kind && group_names.iter().any(|(n, _)| *n == t.name))
                        });
                        if !bound.is_empty() {
                            moves += 1;
                            if moves > cap {
                                return Err(update_cycle(&counts));
                            }
                        }
                        for mv in bound {
                            *counts.entry((mv.kind, mv.name.clone())).or_default() += 1;
                            if let Some(o) = mv.old.filter(|o| *o != mv.new) {
                                map.insert(o, mv.new);
                                work.push_back((o, false));
                                work.push_back((mv.new, true));
                            }
                            moved.push(mv);
                        }
                    } else {
                        let reason = match kind {
                            Kind::Data => "its definition would change with the new definitions",
                            Kind::Term | Kind::Spec | Kind::Law | Kind::Assumption => {
                                "its type would change with the new definitions"
                            }
                        };
                        add_todo(conn, todo, kind, &group_names, reason)?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// Re-checks the properties (`kind` Spec or Law) bound to a member whose dependency moved.
/// Properties have no dependents, so their moves never propagate further.
fn recheck_props(
    conn: &Connection,
    kind: Kind,
    group_names: &[(String, MemberRef)],
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
) -> DbResult<()> {
    let view = load_view(conn, &[])?;
    for (n, m) in group_names {
        let form = stored_prop_form(conn, kind, n)?;
        match prepare_props(conn, &view, &form, false) {
            Err(ds) => {
                if let Some(d) = ds.iter().find(|d| d.code == "internal") {
                    return Err(d.clone());
                }
                let mut reason = describe(&ds);
                if ds
                    .first()
                    .is_some_and(|d| d.code == "spec.effectful_property")
                {
                    reason.push_str(crate::props::locked_note(conn, kind, n)?);
                }
                add_todo(conn, todo, kind, &[(n.clone(), *m)], &reason)?;
            }
            Ok(ps) => {
                for p in &ps {
                    store_prop(conn, p)?;
                    todo.retain(|t| !(t.kind == kind && &t.name == n));
                    moved.extend(bind_prop(conn, p, "propagate")?);
                }
            }
        }
    }
    Ok(())
}

/// Current names that lie on a cycle through the batch `p` would close: names whose members are
/// reachable from the batch's new members and also depend on a member the batch replaces. Names
/// already in the batch are left out.
fn absorbed(conn: &Connection, kind: Kind, p: &Prepared) -> DbResult<Vec<String>> {
    let mut replaced = Vec::new();
    for f in &p.forms {
        if let Some(m) = get_name(conn, kind_of(f), f.name())? {
            replaced.push(m);
        }
    }
    let mut stack: Vec<MemberRef> = Vec::new();
    for g in &p.batch.data_groups {
        for m in &g.members {
            stack.extend(data_refs(m, g.hash));
        }
    }
    for g in &p.batch.term_groups {
        for m in &g.members {
            stack.extend(term_refs(m, g.hash));
        }
    }
    let mut reachable = HashSet::new();
    while let Some(m) = stack.pop() {
        if reachable.insert(m) {
            stack.extend(dependencies(conn, m)?);
        }
    }
    for r in &replaced {
        stack.extend(dependents(conn, *r)?);
    }
    let mut users = HashSet::new();
    while let Some(m) = stack.pop() {
        if users.insert(m) {
            stack.extend(dependents(conn, m)?);
        }
    }
    let mut out = Vec::new();
    for m in reachable.intersection(&users) {
        for (n, _) in names_pointing_to(conn, kind, &m.hash)? {
            if !p.forms.iter().any(|f| f.name() == n) && !out.contains(&n) {
                out.push(n);
            }
        }
    }
    out.sort();
    Ok(out)
}

/// Adds a hint to every diagnostic rooted at an absorbed name, saying why it was re-checked.
fn explain_absorbed(ds: Vec<Diagnostic>, name: &str, absorbed: &[String]) -> Vec<Diagnostic> {
    ds.into_iter()
        .map(|d| {
            let root = d.path.as_deref().and_then(|p| {
                absorbed
                    .iter()
                    .find(|a| p == a.as_str() || p.starts_with(&format!("{a}/")))
            });
            let Some(a) = root else { return d };
            let why = format!(
                "`{a}` was re-checked with `{name}` because the update makes them mutually recursive"
            );
            let hint = match &d.hint {
                Some(h) => format!("{h}; {why}"),
                None => why,
            };
            d.hint(hint)
        })
        .collect()
}

/// One entry per name, from its first old member to its last new one; names that ended where
/// they started are dropped.
pub(crate) fn merge_moves(moved: Vec<Moved>) -> Vec<Moved> {
    let mut out: Vec<Moved> = Vec::new();
    for m in moved {
        match out
            .iter_mut()
            .find(|o| o.kind == m.kind && o.name == m.name)
        {
            Some(o) => o.new = m.new,
            None => out.push(m),
        }
    }
    out.retain(|m| m.old != Some(m.new));
    out
}

/// `form` with `kind`'s name `old` renamed to `new`, or `store.rename_capture` naming `binding`
/// if a local binder there would capture `new`.
fn renamed_form(
    form: &TopLevel,
    kind: Kind,
    old: &str,
    new: &str,
    binding: &str,
) -> Result<TopLevel, Diagnostic> {
    match kind {
        Kind::Term | Kind::Spec | Kind::Law | Kind::Assumption => {
            rename_term(form, old, new).ok_or_else(|| {
                Diagnostic::new(
                    "store.rename_capture",
                    format!(
                        "renaming `{old}` to `{new}` would be captured by a local `{new}` in `{binding}`"
                    ),
                )
                .at_path(&AstPath::root(binding))
                .hint("choose a name that is not used as a local there")
            })
        }
        Kind::Data => Ok(rename_type(form, old, new)),
    }
}

/// `form` (a spec or law) with `kind`'s name `old` renamed to `new`, or `store.rename_capture`
/// naming `binding` if a binder there (a local, or the spec's own name) would capture `new`.
fn renamed_prop(
    form: &Form,
    kind: Kind,
    old: &str,
    new: &str,
    binding: &str,
) -> Result<Form, Diagnostic> {
    rename_in_prop(form, kind, old, new).ok_or_else(|| {
        Diagnostic::new(
            "store.rename_capture",
            format!("renaming `{old}` to `{new}` would be captured in `{binding}`"),
        )
        .at_path(&AstPath::root(binding))
        .hint("choose a name that is not used as a local or as the spec's own name there")
    })
}

/// Rewrites the approved source recorded in a lock (if `kind`/`row` is locked) the way `rename`
/// rewrites the row's current source.
fn rename_lock_source(
    conn: &Connection,
    kind: Kind,
    row: &str,
    renamed: Kind,
    old: &str,
    new: &str,
) -> Res<()> {
    rewrite_lock_source(conn, kind, row, |form| {
        renamed_prop(form, renamed, old, new, row).map_err(one)
    })
}

/// Rewrites the approved source recorded in a lock (if `kind`/`row` is locked) with `rewrite`.
fn rewrite_lock_source(
    conn: &Connection,
    kind: Kind,
    row: &str,
    rewrite: impl FnOnce(&Form) -> Res<Form>,
) -> Res<()> {
    let Some(src) = lock_source(conn, kind, row).map_err(one)? else {
        return Ok(());
    };
    let form = parse_forms(&src)
        .ok()
        .and_then(|fs| fs.into_iter().next())
        .ok_or_else(|| one(internal("a lock's approved source does not parse")))?;
    let r = rewrite(&form)?.to_sexpr().to_string();
    if r != src {
        set_lock_source(conn, kind, row, &r).map_err(one)?;
    }
    Ok(())
}

impl Codebase {
    /// Another process (a CLI write, say) may hold the image's write lock, for instance while
    /// adequacy runs a long `scratch`. Wait for it rather than failing at once with "database is
    /// locked", which would make adequacy silently drop mutants.
    fn wait_when_busy(conn: &Connection) -> Result<(), Diagnostic> {
        conn.busy_timeout(Duration::from_secs(5)).map_err(internal)
    }

    pub fn open(path: impl AsRef<Path>) -> Result<Codebase, Diagnostic> {
        let conn = Connection::open(path).map_err(internal)?;
        Self::wait_when_busy(&conn)?;
        init(&conn)?;
        crate::prelude::ensure(&conn)?;
        Ok(Codebase {
            conn,
            lenient: false,
        })
    }

    /// Opens an image of any format read-only, without setting it up: for `alang migrate`, which
    /// exports it. Writing through the result fails. Groups in the old format decode with
    /// closed empty rows.
    pub fn open_legacy(path: impl AsRef<Path>) -> Result<Codebase, Diagnostic> {
        let conn = Connection::open_with_flags(
            path,
            rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY | rusqlite::OpenFlags::SQLITE_OPEN_NO_MUTEX,
        )
        .map_err(internal)?;
        Self::wait_when_busy(&conn)?;
        Ok(Codebase {
            conn,
            lenient: false,
        })
    }

    pub fn open_in_memory() -> Result<Codebase, Diagnostic> {
        let conn = Connection::open_in_memory().map_err(internal)?;
        Self::wait_when_busy(&conn)?;
        init(&conn)?;
        crate::prelude::ensure(&conn)?;
        Ok(Codebase {
            conn,
            lenient: false,
        })
    }

    /// Import mode (plan A12): properties refused by the effect rule are still stored, with a
    /// todo entry, so an old image always imports. Only `import` and `migrate` use it.
    pub fn set_lenient_import(&mut self, on: bool) {
        self.lenient = on;
    }

    /// Adds new names: data types and definitions that may refer to each other and to anything
    /// already named, and specs and laws about them. Code is added first, so properties may use
    /// definitions from the same batch. The source may start with `(namespace …)` and `(use …)`.
    pub fn define(&mut self, source: &str) -> Res<Defined> {
        self.define_batches(&[source])
    }

    /// `define` for several sources at once, each with its own directives (an imported tree has
    /// one per file). Each can use the names any of them define.
    pub fn define_batches(&mut self, sources: &[&str]) -> Res<Defined> {
        let forms = resolve_sources(&self.conn, sources)?;
        // Not in `define_forms`: install defines under a mount it hasn't recorded yet.
        let libs = all_libs(&self.conn).map_err(one)?;
        for f in &forms {
            refuse_read_only_in(&libs, f.name()).map_err(one)?;
        }
        self.define_forms(forms)
    }

    /// `define` for forms whose binders and references are already full names: no directives,
    /// no resolution.
    pub(crate) fn define_forms(&mut self, forms: Vec<Form>) -> Res<Defined> {
        let mut code = Vec::new();
        let mut props = Vec::new();
        let mut assumes = Vec::new();
        for f in forms {
            match f {
                Form::Top(t) => code.push(t),
                Form::AssumeTotal(a) => assumes.push(a),
                other => props.push(other),
            }
        }
        check_binders(&code)?;
        check_prop_names(&self.conn, &props, &code)?;
        let mut errs = Vec::new();
        for f in &code {
            if get_name(&self.conn, kind_of(f), f.name())
                .map_err(one)?
                .is_some()
            {
                errs.push(
                    Diagnostic::new(
                        "store.name_exists",
                        format!("`{}` is already defined", f.name()),
                    )
                    .at_path(&AstPath::root(f.name()))
                    .hint("use update to replace it"),
                );
            }
            if kind_of(f) == Kind::Term
                && get_name(&self.conn, Kind::Law, f.name())
                    .map_err(one)?
                    .is_some()
            {
                errs.push(
                    Diagnostic::new(
                        "store.name_exists",
                        format!("a law named `{}` exists", f.name()),
                    )
                    .at_path(&AstPath::root(f.name()))
                    .hint("choose another name for the definition"),
                );
            }
        }
        // An assumption names a definition of the batch or a stored one.
        for a in &assumes {
            let in_batch = code
                .iter()
                .any(|f| kind_of(f) == Kind::Term && f.name() == a.name);
            if !in_batch
                && get_name(&self.conn, Kind::Term, &a.name)
                    .map_err(one)?
                    .is_none()
            {
                errs.push(crate::assume::unknown(&a.name));
            }
        }
        if !errs.is_empty() {
            return Err(errs);
        }
        let tx = self.conn.savepoint().map_err(|e| one(internal(e)))?;
        let mut items = Vec::new();
        let mut refines = Vec::new();
        if !code.is_empty() || (props.is_empty() && assumes.is_empty()) {
            // The batch's assumptions apply to its own code (plan A11).
            let assumed: Vec<String> = assumes.iter().map(|a| a.name.clone()).collect();
            let p = prepare_assuming(&tx, code, &assumed)?;
            store(&tx, &p).map_err(one)?;
            bind(&tx, &p, "define").map_err(one)?;
            items = p.items();
        }
        // After the code they are about, before the properties that may rely on them. A todo
        // the re-check makes stays stored, as in `update`.
        let (mut moved, mut todo) = (Vec::new(), Vec::new());
        for a in &assumes {
            let m = crate::assume::define_assumption(&tx, &a.name, &mut moved, &mut todo)
                .map_err(one)?;
            items.push(Item {
                kind: Kind::Assumption,
                name: a.name.clone(),
                hash: m.hash,
                idx: m.idx,
                type_text: String::new(),
                notes: 0,
                matched_notes: Vec::new(),
            });
        }
        if !props.is_empty() {
            let view = load_view(&tx, &[]).map_err(one)?;
            let mut prepared = Vec::new();
            for f in &props {
                match prepare_props(&tx, &view, f, self.lenient) {
                    Ok(ps) => prepared.extend(ps),
                    Err(ds) => errs.extend(ds),
                }
            }
            if !errs.is_empty() {
                return Err(errs);
            }
            refines = prepared
                .iter()
                .filter_map(crate::props::PreparedProp::refinement)
                .collect();
            let mut todo = Vec::new();
            for p in &prepared {
                store_prop(&tx, p).map_err(one)?;
                bind_prop(&tx, p, "define").map_err(one)?;
                if let Some(d) = &p.effectful {
                    add_todo(
                        &tx,
                        &mut todo,
                        p.kind,
                        &[(p.name.clone(), p.member())],
                        &format!("{}: {}", d.code, d.message),
                    )
                    .map_err(one)?;
                }
                items.push(p.item());
            }
        }
        tx.commit().map_err(|e| one(internal(e)))?;
        Ok(Defined { items, refines })
    }

    /// Replaces `name` with the single form in `source`, then re-checks everything that depends
    /// on it. A dependent whose re-check fails goes to todo; one whose type is unchanged is
    /// re-bound silently; one whose type changes goes to todo too.
    ///
    /// The form may name its target in full (with no `namespace` directive) or relative to the
    /// target's namespace (`(def area …)` for `geo.area`). Either way, the names it mentions are
    /// resolved in the target's namespace, plus any `use`s the source has.
    ///
    /// If the new form would close a cycle, the current names on that cycle are re-checked with
    /// it as one mutually recursive group ("absorbed"); if any of them fails, the update fails.
    ///
    /// Known limitation: absorption is decided over members, not source names. A name that
    /// reaches the replaced member only through an alias (and is in todo, still pointing at an
    /// old version) can be absorbed and make the update fail. Workaround: fix that name first.
    pub fn update(&mut self, name: &str, source: &str) -> Res<Updated> {
        self.update_capped(name, source, None)
    }

    /// `update`, with at most `cap` group moves in propagation (`move_cap` when `None`).
    fn update_capped(&mut self, name: &str, source: &str, cap: Option<usize>) -> Res<Updated> {
        refuse_read_only(&self.conn, name).map_err(one)?;
        let form = resolve_update(&self.conn, name, source)?;
        if form.name() != name {
            return Err(one(Diagnostic::new(
                "store.update_mismatch",
                format!("the source defines `{}`, not `{name}`", form.name()),
            )
            .at_path(&AstPath::root(name))));
        }
        let form = match form {
            Form::Top(t) => t,
            Form::AssumeTotal(a) => return self.reaffirm(&a.name),
            other => return self.update_props(name, other),
        };
        let kind = kind_of(&form);
        let tx = self.conn.savepoint().map_err(|e| one(internal(e)))?;
        let Some(old) = get_name(&tx, kind, name).map_err(one)? else {
            return Err(one(
                not_found(&tx, name).hint("use define to add a new name")
            ));
        };
        // Mutually recursive siblings are re-checked with the new form; aliases of the updated
        // member (same idx) are not siblings and stay where they are.
        let mut forms = vec![form];
        for (sibling, m) in names_pointing_to(&tx, kind, &old.hash).map_err(one)? {
            if m.idx != old.idx {
                forms.push(stored_form(&tx, kind, &sibling).map_err(one)?);
            }
        }
        // Names on a cycle the new form would close are absorbed into the batch, so the checker
        // groups them with it; repeat until the batch stops growing.
        let mut absorbed_names: Vec<String> = Vec::new();
        let p = loop {
            let p = prepare(&tx, forms.clone())
                .map_err(|ds| explain_absorbed(ds, name, &absorbed_names))?;
            let extra = absorbed(&tx, kind, &p).map_err(one)?;
            if extra.is_empty() {
                break p;
            }
            for n in extra {
                forms.push(stored_form(&tx, kind, &n).map_err(one)?);
                absorbed_names.push(n);
            }
        };
        store(&tx, &p).map_err(one)?;
        let mut moved = bind(&tx, &p, "update").map_err(one)?;
        let mut todo = Vec::new();
        let cap = match cap {
            Some(c) => c,
            None => move_cap(&tx).map_err(one)?,
        };
        let frozen: Vec<String> = all_libs(&tx)
            .map_err(one)?
            .into_iter()
            .map(|l| l.mount)
            .collect();
        propagate(&tx, &mut moved, &mut todo, cap, &frozen).map_err(one)?;
        tx.commit().map_err(|e| one(internal(e)))?;
        Ok(Updated {
            moved: merge_moves(moved),
            todo,
            refines: Vec::new(),
        })
    }

    /// Replaces the spec for `name` (all of its properties) or the law `name`. Properties the new
    /// spec no longer has are unbound.
    fn update_props(&mut self, name: &str, form: Form) -> Res<Updated> {
        let kind = if matches!(form, Form::Spec(_)) {
            Kind::Spec
        } else {
            Kind::Law
        };
        let tx = self.conn.savepoint().map_err(|e| one(internal(e)))?;
        let old: Vec<(String, MemberRef)> = match kind {
            Kind::Spec => spec_rows(&tx, name).map_err(one)?,
            _ => get_name(&tx, Kind::Law, name)
                .map_err(one)?
                .map(|m| (name.to_string(), m))
                .into_iter()
                .collect(),
        };
        if old.is_empty() {
            let what = if kind == Kind::Spec { "spec" } else { "law" };
            return Err(one(Diagnostic::new(
                "store.not_found",
                format!("`{name}` has no {what} to update"),
            )
            .at_path(&AstPath::root(name))
            .hint("use define to add it")));
        }
        check_updated_rows(&tx, &form)?;
        let kept: Vec<String> = match &form {
            Form::Spec(s) => s
                .props
                .iter()
                .map(|p| format!("{}/{}", s.name, p.name))
                .collect(),
            _ => vec![name.to_string()],
        };
        refuse_locked_drops(&tx, kind, name, &old, &kept).map_err(one)?;
        let view = load_view(&tx, &[]).map_err(one)?;
        let prepared = prepare_props(&tx, &view, &form, false)?;
        let new_rows: Vec<(String, MemberRef, String)> = prepared
            .iter()
            .map(|p| (p.name.clone(), p.member(), p.source.clone()))
            .collect();
        refuse_locked_changes(&tx, kind, name, &old, &new_rows).map_err(one)?;
        let mut moved = Vec::new();
        for p in &prepared {
            store_prop(&tx, p).map_err(one)?;
            moved.extend(bind_prop(&tx, p, "update").map_err(one)?);
        }
        for (n, _) in &old {
            if !prepared.iter().any(|p| &p.name == n) {
                set_name(&tx, kind, n, None, "update").map_err(one)?;
                clear_todo(&tx, kind, n).map_err(one)?;
            }
        }
        tx.commit().map_err(|e| one(internal(e)))?;
        let refines = prepared
            .iter()
            .filter_map(crate::props::PreparedProp::refinement)
            .collect();
        Ok(Updated {
            moved,
            todo: Vec::new(),
            refines,
        })
    }

    /// Renames a data type or definition. Hashes don't change. The renamed binding's own source
    /// is rewritten (its binder and any self-reference), and so is every current binding whose
    /// source mentions `old` free, so later re-checks still resolve. Other aliases of the renamed
    /// member keep their sources.
    pub fn rename(&mut self, kind: Kind, old: &str, new: &str) -> Res<()> {
        for n in [old, new] {
            refuse_read_only(&self.conn, n).map_err(one)?;
        }
        refuse_locked_rename(&self.conn, kind, old).map_err(one)?;
        let valid = is_valid_symbol(new)
            && match kind {
                Kind::Term => is_var_name(new) && !Env::new().builtins.contains_key(new),
                Kind::Data => {
                    is_ctor_name(new)
                        && !BUILTIN_TYPES.iter().any(|(n, _)| *n == new)
                        && !alang_types::PRELUDE.iter().any(|(n, _)| *n == new)
                }
                Kind::Spec | Kind::Law | Kind::Assumption => false,
            };
        if new.contains('#') {
            return Err(one(hash_in_name(new, old)));
        }
        if !valid {
            return Err(one(
                Diagnostic::new(
                    "store.invalid_name",
                    format!("`{new}` is not a valid {} name", kind.as_str()),
                )
                .at_path(&AstPath::root(old))
                .hint(match kind {
                    Kind::Term => "definition names start with a lowercase letter or symbol and may not be built-ins",
                    Kind::Data => "type names start with an uppercase letter and may not be built-in or prelude types",
                    Kind::Spec | Kind::Law | Kind::Assumption => "specs, laws and assumptions are renamed along with the definitions they mention",
                }),
            ));
        }
        // A namespaced name may not end in a built-in name (as `define` refuses).
        if let Some(what) = match kind {
            Kind::Term => Some("definition"),
            Kind::Data => Some("type"),
            Kind::Spec | Kind::Law | Kind::Assumption => None,
        } {
            reserved(new, what).map_err(|d| one(d.at_path(&AstPath::root(old))))?;
        }
        if kind == Kind::Data && namespace_of(old) != namespace_of(new) {
            return Err(one(Diagnostic::new(
                "store.rename_namespace",
                format!("`{old}` and `{new}` are in different namespaces"),
            )
            .at_path(&AstPath::root(old))
            .hint("a type's constructors live in its namespace; use rename_namespace to move the whole namespace")));
        }
        let tx = self.conn.savepoint().map_err(|e| one(internal(e)))?;
        let Some(m) = get_name(&tx, kind, old).map_err(one)? else {
            let mut d = not_found(&tx, old);
            let other = match kind {
                Kind::Term => Kind::Data,
                _ => Kind::Term,
            };
            if get_name(&tx, other, old).map_err(one)?.is_some() {
                d = d.hint(match kind {
                    Kind::Term => format!("`{old}` is a data type, not a definition"),
                    _ => format!("`{old}` is a definition, not a data type"),
                });
            }
            return Err(one(d));
        };
        if get_name(&tx, kind, new).map_err(one)?.is_some() {
            return Err(one(Diagnostic::new(
                "store.name_exists",
                format!("`{new}` is already defined"),
            )
            .at_path(&AstPath::root(new))));
        }
        if kind == Kind::Term && get_name(&tx, Kind::Law, new).map_err(one)?.is_some() {
            return Err(one(Diagnostic::new(
                "store.name_exists",
                format!("a law named `{new}` exists"),
            )
            .at_path(&AstPath::root(new))));
        }
        if kind == Kind::Term && get_name(&tx, Kind::Assumption, new).map_err(one)?.is_some() {
            return Err(one(Diagnostic::new(
                "store.name_exists",
                format!("an assumption about `{new}` exists, though `{new}` is not defined"),
            )
            .at_path(&AstPath::root(new))
            .hint(format!("remove it with unassume `{new}` first"))));
        }
        if kind == Kind::Term
            && !spec_rows(&tx, old).map_err(one)?.is_empty()
            && !spec_rows(&tx, new).map_err(one)?.is_empty()
        {
            return Err(one(Diagnostic::new(
                "store.name_exists",
                format!("`{new}` already has a spec"),
            )
            .at_path(&AstPath::root(new))
            .hint("both names have specs; update one of them first")));
        }
        if kind == Kind::Term {
            for (row, _) in spec_rows(&tx, old).map_err(one)? {
                let new_row = prop_name(new, prop_part(&row));
                if get_name(&tx, Kind::Law, &new_row).map_err(one)?.is_some() {
                    return Err(one(Diagnostic::new(
                        "store.name_exists",
                        format!("`{old}`'s spec property `{row}` would become `{new_row}`, which a law has"),
                    )
                    .at_path(&AstPath::root(new))
                    .hint("law names and spec property names (`target/prop`) must differ; rename or update the law first")));
                }
            }
        }
        let own = stored_form(&tx, kind, old).map_err(one)?;
        let own = renamed_form(&own, kind, old, new, old).map_err(one)?;
        set_name(&tx, kind, old, None, &format!("rename to {new}")).map_err(one)?;
        set_name(
            &tx,
            kind,
            new,
            Some((m, &own.to_sexpr().to_string())),
            &format!("rename from {old}"),
        )
        .map_err(one)?;
        rename_todo(&tx, kind, old, new).map_err(one)?;
        notes::rename_notes(&tx, kind, old, new).map_err(one)?;
        // The renamed definition's spec moves with it.
        if kind == Kind::Term {
            for (row, pm) in spec_rows(&tx, old).map_err(one)? {
                let form = stored_prop_form(&tx, Kind::Spec, &row).map_err(one)?;
                let form = renamed_prop(&form, kind, old, new, &row).map_err(one)?;
                let new_row = prop_name(new, prop_part(&row));
                set_name(&tx, Kind::Spec, &row, None, &format!("rename to {new_row}"))
                    .map_err(one)?;
                set_name(
                    &tx,
                    Kind::Spec,
                    &new_row,
                    Some((pm, &form.to_sexpr().to_string())),
                    &format!("rename from {row}"),
                )
                .map_err(one)?;
                rename_todo(&tx, Kind::Spec, &row, &new_row).map_err(one)?;
                rename_lock(&tx, Kind::Spec, &row, &new_row).map_err(one)?;
                rename_lock_source(&tx, Kind::Spec, &new_row, kind, old, new)?;
            }
            // So does its assumption: the group names the member, so its hash stays.
            if let Some(am) = get_name(&tx, Kind::Assumption, old).map_err(one)? {
                let src = AssumeDecl {
                    name: new.to_string(),
                }
                .to_sexpr()
                .to_string();
                set_name(
                    &tx,
                    Kind::Assumption,
                    old,
                    None,
                    &format!("rename to {new}"),
                )
                .map_err(one)?;
                set_name(
                    &tx,
                    Kind::Assumption,
                    new,
                    Some((am, &src)),
                    &format!("rename from {old}"),
                )
                .map_err(one)?;
                rename_todo(&tx, Kind::Assumption, old, new).map_err(one)?;
                // Its lock goes with it, as a spec row's does, still approving the same member.
                rename_lock(&tx, Kind::Assumption, old, new).map_err(one)?;
                rename_lock_source(&tx, Kind::Assumption, new, kind, old, new)?;
            }
        }
        // Every other current binding whose source mentions `old` free: terms can be mentioned
        // by terms, specs and laws; data types by everything.
        let scopes: &[Kind] = match kind {
            Kind::Term => &[Kind::Term, Kind::Spec, Kind::Law],
            // An assumption names only its term.
            Kind::Data => &[Kind::Data, Kind::Term, Kind::Spec, Kind::Law],
            Kind::Spec | Kind::Law | Kind::Assumption => &[],
        };
        for &k in scopes {
            for (n, _) in names(&tx, k).map_err(one)? {
                if k == kind && n == new {
                    continue;
                }
                let (src, renamed) = if k.is_prop() {
                    rename_lock_source(&tx, k, &n, kind, old, new)?;
                    let form = stored_prop_form(&tx, k, &n).map_err(one)?;
                    let r = renamed_prop(&form, kind, old, new, &n).map_err(one)?;
                    (form.to_sexpr().to_string(), r.to_sexpr().to_string())
                } else {
                    let form = stored_form(&tx, k, &n).map_err(one)?;
                    let r = renamed_form(&form, kind, old, new, &n).map_err(one)?;
                    (form.to_sexpr().to_string(), r.to_sexpr().to_string())
                };
                if renamed != src {
                    set_name_source(&tx, k, &n, &renamed).map_err(one)?;
                }
            }
        }
        tx.commit().map_err(|e| one(internal(e)))?;
        Ok(())
    }

    /// Moves every name in the namespace `old` (at any depth) to `new`: `geo.area` becomes
    /// `shapes.area`, data types take their constructors along, and specs (`geo.area/p`) and laws
    /// move with them. Every stored source that mentions them is rewritten, and todo entries and
    /// notes follow; hashes don't change. Returns each move, sorted by kind and name.
    pub fn rename_namespace(&mut self, old: &str, new: &str) -> Res<Vec<(Kind, String, String)>> {
        for n in [old, new] {
            // A name with an empty segment (`a..b`, `+.`) is atomic, not a namespace (R5).
            let atomic_dotted = segments(n).len() == 1 && n.contains('.');
            if n.is_empty()
                || n.contains('#')
                || n.contains('/')
                || atomic_dotted
                || !is_valid_symbol(n)
            {
                return Err(one(Diagnostic::new(
                    "store.invalid_name",
                    format!("`{n}` is not a valid namespace"),
                )
                .hint("a namespace is one or more non-empty segments separated by `.`, without `#` or `/`")));
            }
        }
        let nested = |a: &str, b: &str| a.strip_prefix(b).is_some_and(|r| r.starts_with('.'));
        if old == new || nested(old, new) || nested(new, old) {
            return Err(one(Diagnostic::new(
                "store.invalid_name",
                format!("cannot move the namespace `{old}` to `{new}`"),
            )
            .hint("a namespace can't move into itself, inside itself or to its parent; move it somewhere else first")));
        }
        for n in [old, new] {
            refuse_mount_overlap(&self.conn, n).map_err(one)?;
        }
        // A data type, definition, law or constructor name under `old`, moved under `new`. Only
        // namespace segments count, so the atomic `a..b` and the name `old` itself stay put.
        let moved_name = |n: &str| -> Option<String> {
            let ns = namespace_of(n);
            let rest = ns.strip_prefix(old)?;
            (rest.is_empty() || rest.starts_with('.'))
                .then(|| format!("{new}{rest}.{}", last_segment(n)))
        };
        // A spec row `target/prop` moves with its target.
        let moved = |kind: Kind, n: &str| -> Option<String> {
            match kind {
                Kind::Spec => moved_name(spec_target(n)).map(|t| prop_name(&t, prop_part(n))),
                _ => moved_name(n),
            }
        };
        let tx = self.conn.savepoint().map_err(|e| one(internal(e)))?;
        let mut moves: Vec<(Kind, String, String, MemberRef)> = Vec::new();
        for kind in Kind::ALL {
            for (n, m) in names(&tx, kind).map_err(one)? {
                if let Some(to) = moved(kind, &n) {
                    moves.push((kind, n, to, m));
                }
            }
        }
        if moves.is_empty() {
            return Err(one(Diagnostic::new(
                "store.not_found",
                format!("nothing is in the namespace `{old}`"),
            )));
        }
        // As a batch of `rename`s: a locked law is never renamed, so it keeps the whole
        // namespace put (checked before anything is written). A moved definition's locked spec
        // rows move with it, and a drifted lock whose row is gone stays where it is.
        let mut locked = Vec::new();
        for (kind, from, _, _) in &moves {
            if *kind == Kind::Law
                && let Err(d) = refuse_locked_rename(&tx, *kind, from)
            {
                locked.push(d);
            }
        }
        if !locked.is_empty() {
            return Err(locked);
        }
        // A moved name keeps its last segment, which `define` already kept off built-in names,
        // but check rather than trust that.
        for (kind, from, to, _) in &moves {
            let what = match kind {
                Kind::Data => "type",
                Kind::Term => "definition",
                Kind::Law => "law",
                Kind::Spec | Kind::Assumption => continue,
            };
            reserved(to, what).map_err(|d| one(d.at_path(&AstPath::root(from.as_str()))))?;
        }
        // A name taken at the destination by its own kind or one that shares its names (terms
        // and laws; laws and spec rows). `new` isn't nested in `old`, so no destination is
        // itself moved.
        let taken = |to: &str, what: &str| {
            Diagnostic::new("store.name_exists", format!("`{to}` is already {what}"))
                .at_path(&AstPath::root(to))
        };
        for (kind, _, to, _) in &moves {
            let clashes: &[Kind] = match kind {
                Kind::Data => &[Kind::Data],
                Kind::Term => &[Kind::Term, Kind::Law],
                Kind::Spec => &[Kind::Spec, Kind::Law],
                Kind::Law => &[Kind::Law, Kind::Term, Kind::Spec],
                Kind::Assumption => &[Kind::Assumption],
            };
            for &k in clashes {
                if get_name(&tx, k, to).map_err(one)?.is_some() {
                    let what = match k {
                        Kind::Data => "a data type",
                        Kind::Term => "a definition",
                        Kind::Spec => "a spec property",
                        Kind::Law => "a law",
                        Kind::Assumption => "assumed total",
                    };
                    return Err(one(taken(to, what)));
                }
            }
        }
        // A spec that moves must not merge into one already at its destination (as `rename`
        // refuses when both names have specs). A definition may move onto a name that only has
        // a spec: that spec is then its own.
        let mut targets: Vec<&str> = moves
            .iter()
            .filter(|(k, ..)| *k == Kind::Spec)
            .map(|(_, _, to, _)| spec_target(to))
            .collect();
        targets.sort_unstable();
        targets.dedup();
        for t in targets {
            if !spec_rows(&tx, t).map_err(one)?.is_empty() {
                return Err(one(Diagnostic::new(
                    "store.name_exists",
                    format!("`{t}` already has a spec"),
                )
                .at_path(&AstPath::root(t))
                .hint("both namespaces have a spec for it; update one of them first")));
            }
        }
        // Constructors aren't names of their own, so check them against the environment.
        let ctors: HashSet<String> = load_view(&tx, &[])
            .map_err(one)?
            .env
            .ctors
            .into_keys()
            .collect();
        for c in &ctors {
            if let Some(to) = moved_name(c) {
                if ctors.contains(&to) {
                    return Err(one(taken(&to, "a constructor")));
                }
                reserved(&to, "constructor").map_err(one)?;
            }
        }
        // Every current binding's source, rewritten from the old names. Full names under `old`
        // all contain `.`, which local names never do, so nothing can be captured.
        let mut rename = |site: Site<'_>, name: &str, _: &[String]| {
            Ok(match site {
                Site::Local => name.to_string(),
                _ => moved_name(name).unwrap_or_else(|| name.to_string()),
            })
        };
        let mut sources: HashMap<(Kind, String), (String, String)> = HashMap::new();
        for kind in Kind::ALL {
            for (n, _) in names(&tx, kind).map_err(one)? {
                let (src, new_src) = if kind.is_prop() || kind == Kind::Assumption {
                    let form = stored_prop_form(&tx, kind, &n).map_err(one)?;
                    let to =
                        map_form(&form, &mut rename).expect("renaming a namespace never fails");
                    (form.to_sexpr().to_string(), to.to_sexpr().to_string())
                } else {
                    let form = stored_form(&tx, kind, &n).map_err(one)?;
                    let to = map_top(&form, &mut rename).expect("renaming a namespace never fails");
                    (form.to_sexpr().to_string(), to.to_sexpr().to_string())
                };
                sources.insert((kind, n), (src, new_src));
            }
        }
        for (kind, from, to, m) in &moves {
            let (_, src) = sources
                .remove(&(*kind, from.clone()))
                .expect("every name has a source");
            set_name(&tx, *kind, from, None, &format!("rename to {to}")).map_err(one)?;
            set_name(
                &tx,
                *kind,
                to,
                Some((*m, &src)),
                &format!("rename from {from}"),
            )
            .map_err(one)?;
            rename_todo(&tx, *kind, from, to).map_err(one)?;
            notes::rename_notes(&tx, *kind, from, to).map_err(one)?;
            // A moved row's lock goes with it (replacing any stale lock at `to`), as in `rename`.
            if kind.is_lockable() {
                rename_lock(&tx, *kind, from, to).map_err(one)?;
            }
        }
        // What's left are the bindings that stay put.
        for ((kind, n), (src, new_src)) in &sources {
            if src != new_src {
                set_name_source(&tx, *kind, n, new_src).map_err(one)?;
            }
        }
        // Every current locked row's approved source, moved or not, follows the moved names it
        // mentions, as `rename` keeps it in step.
        let stayed = sources.keys().map(|(k, n)| (*k, n.as_str()));
        let arrived = moves.iter().map(|(k, _, to, _)| (*k, to.as_str()));
        for (kind, n) in stayed.chain(arrived).filter(|(k, _)| k.is_lockable()) {
            rewrite_lock_source(&tx, kind, n, |form| {
                Ok(map_form(form, &mut rename).expect("renaming a namespace never fails"))
            })?;
        }
        tx.commit().map_err(|e| one(internal(e)))?;
        let mut out: Vec<(Kind, String, String)> =
            moves.into_iter().map(|(k, f, t, _)| (k, f, t)).collect();
        out.sort();
        Ok(out)
    }

    /// The checker environment of the current namespace (for evaluating expressions).
    pub fn env(&self) -> Result<Env, Diagnostic> {
        Ok(load_view(&self.conn, &[])?.env)
    }

    /// The data types of a stored group, verified against its hash.
    pub fn data_group(&self, hash: &Hash) -> Result<Vec<HData>, Diagnostic> {
        load_data_group(&self.conn, *hash)
    }

    /// The definitions of a stored group, verified against its hash.
    pub fn term_group(&self, hash: &Hash) -> Result<Vec<HDef>, Diagnostic> {
        load_term_group(&self.conn, *hash)
    }

    /// A definition member's current name, or `Name#hash` when it has none.
    pub fn term_name(&self, hash: &Hash, idx: u32) -> Result<String, Diagnostic> {
        member_name(&self.conn, Kind::Term, MemberRef { hash: *hash, idx })
    }

    /// A data member's current name, or `Name#hash` when it has none.
    pub fn data_name(&self, hash: &Hash, idx: u32) -> Result<String, Diagnostic> {
        member_name(&self.conn, Kind::Data, MemberRef { hash: *hash, idx })
    }

    /// The environment and resolver for evaluating expressions, from one load of the namespace.
    pub fn eval_context(&self) -> Result<EvalContext, Diagnostic> {
        Ok(EvalContext::new(load_view(&self.conn, &[])?))
    }

    /// Finds the member `name` refers to: a current name, a display name `Name#prefix` (a member
    /// first stored as `Name` whose hash starts with the hex `prefix`), or a full hex hash, alone
    /// for member 0 of its group or as `HASH:N` for member N. The third element is `name` when
    /// it is a current name.
    fn lookup(&self, name: &str) -> Result<(Kind, MemberRef, Option<String>), Diagnostic> {
        if let Some(m) = get_name(&self.conn, Kind::Term, name)? {
            return Ok((Kind::Term, m, Some(name.to_string())));
        }
        if let Some(m) = get_name(&self.conn, Kind::Data, name)? {
            return Ok((Kind::Data, m, Some(name.to_string())));
        }
        for kind in [Kind::Spec, Kind::Law] {
            if let Some(m) = get_name(&self.conn, kind, name)? {
                return Ok((kind, m, Some(name.to_string())));
            }
        }
        if let Some((display, prefix)) = name.split_once('#') {
            let hex = |c: char| matches!(c, '0'..='9' | 'a'..='f');
            let found: Vec<(Kind, MemberRef)> = if prefix.chars().all(hex) {
                members_named(&self.conn, display)?
                    .into_iter()
                    .filter(|(_, m)| m.hash.to_string().starts_with(prefix))
                    .collect()
            } else {
                Vec::new()
            };
            return match found.as_slice() {
                [] => Err(not_found(&self.conn, name)),
                [(kind, m)] => Ok((*kind, *m, None)),
                _ => {
                    let candidates: Vec<String> = found
                        .iter()
                        .map(|(_, m)| {
                            format!("{display}#{} ({}:{})", m.hash.short(), m.hash, m.idx)
                        })
                        .collect();
                    Err(Diagnostic::new(
                        "store.ambiguous",
                        format!(
                            "`{name}` matches several members: {}",
                            candidates.join(", ")
                        ),
                    )
                    .at_path(&AstPath::root(name))
                    .hint("use a longer hash prefix, or the full hash"))
                }
            };
        }
        let (hex, idx) = match name.split_once(':') {
            Some((h, i)) => (h, i.parse::<u32>().ok()),
            None => (name, Some(0)),
        };
        if let (Some(hash), Some(idx)) = (Hash::from_hex(hex), idx) {
            let m = MemberRef { hash, idx };
            if let Some(row) = member(&self.conn, m)? {
                return Ok((row.kind, m, None));
            }
        }
        Err(not_found(&self.conn, name))
    }

    /// Describes member `m` under `name` (a current name bound to it), or under its
    /// `Name#hash` display name when `name` is `None`.
    pub(crate) fn item(
        &self,
        view: &View,
        m: MemberRef,
        kind: Kind,
        name: Option<String>,
    ) -> Result<Item, Diagnostic> {
        let notes = match &name {
            Some(n) => notes::count(&self.conn, kind, n)?,
            None => 0,
        };
        self.item_with_notes(view, m, kind, name, notes)
    }

    /// `item` with the note count already known (0 when `name` is `None`).
    pub(crate) fn item_with_notes(
        &self,
        view: &View,
        m: MemberRef,
        kind: Kind,
        name: Option<String>,
        notes: u32,
    ) -> Result<Item, Diagnostic> {
        let current = name.is_some();
        let name = match name {
            Some(n) => n,
            None => unnamed(&self.conn, m)?,
        };
        let type_text = match kind {
            Kind::Term => view
                .env
                .globals
                .get(&name)
                .filter(|_| current)
                .map(|s| type_text(&s.to_surface()))
                .unwrap_or_default(),
            Kind::Spec | Kind::Law => load_term_group(&self.conn, m.hash)?
                .get(m.idx as usize)
                .and_then(|d| def_scheme(d, m.hash, &view.data_names).ok())
                .map(|s| shown_prop_type(kind, &s))
                .unwrap_or_default(),
            Kind::Assumption => String::new(),
            Kind::Data => {
                let arity = match view.data_names.get(&m).and_then(|n| view.env.data(n)) {
                    Some(d) => d.params.len(),
                    None => {
                        load_data_group(&self.conn, m.hash)?
                            .get(m.idx as usize)
                            .ok_or_else(|| internal("member index out of range"))?
                            .params as usize
                    }
                };
                data_head(&name, arity)
            }
        };
        Ok(Item {
            kind,
            name,
            hash: m.hash,
            idx: m.idx,
            type_text,
            notes,
            matched_notes: Vec::new(),
        })
    }

    /// One item per current name bound to `m`, or its `Name#hash` display when it has none.
    fn items_of(&self, view: &View, m: MemberRef) -> Result<Vec<Item>, Diagnostic> {
        let row = member(&self.conn, m)?.ok_or_else(|| internal("missing member row"))?;
        let current: Vec<String> = names_pointing_to(&self.conn, row.kind, &m.hash)?
            .into_iter()
            .filter(|(_, r)| *r == m)
            .map(|(n, _)| n)
            .collect();
        if current.is_empty() {
            return Ok(vec![self.item(view, m, row.kind, None)?]);
        }
        current
            .into_iter()
            .map(|n| self.item(view, m, row.kind, Some(n)))
            .collect()
    }

    /// Items for every member in `ms`, sorted by name.
    fn items_sorted(&self, view: &View, ms: Vec<MemberRef>) -> Result<Vec<Item>, Diagnostic> {
        let mut out = Vec::new();
        for m in ms {
            out.extend(self.items_of(view, m)?);
        }
        out.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(out)
    }

    pub fn view(&self, name: &str) -> Result<Viewed, Diagnostic> {
        let (kind, m, current) = self.lookup(name)?;
        let view = load_view(&self.conn, &[])?;
        // A member found by display name or hash is shown under a current name bound to it, if
        // it has one, and otherwise under its display name with the source it was stored with.
        let current = match current {
            Some(n) => Some(n),
            None => names_pointing_to(&self.conn, kind, &m.hash)?
                .into_iter()
                .find(|(_, r)| *r == m)
                .map(|(n, _)| n),
        };
        let scope = Scope::from_env(&view.env);
        let source = match &current {
            Some(n) => display_form(&self.conn, &scope, kind, n)?,
            None => {
                member(&self.conn, m)?
                    .ok_or_else(|| internal("missing member row"))?
                    .source
            }
        };
        let notes = match &current {
            Some(n) => notes::summary(&self.conn, kind, n, m)?,
            None => None,
        };
        let spec = match &current {
            Some(n) if kind == Kind::Term => spec_display(&self.conn, &scope, n)?,
            _ => None,
        };
        let item = self.item_with_notes(&view, m, kind, current, notes.map_or(0, |s| s.count))?;
        Ok(Viewed {
            item,
            source,
            notes,
            spec,
        })
    }

    /// The member `name` of `kind` points at now, if it is a current name. A spec row is
    /// named `target/prop`; an assumption by its term's name.
    pub fn current_member(&self, kind: Kind, name: &str) -> Result<Option<MemberRef>, Diagnostic> {
        get_name(&self.conn, kind, name)
    }

    /// The stored source of the current `name` of `kind`: full names and no directives, as
    /// `update` accepts it and as hashes see it. `view` shows it with short names instead; parse
    /// this one. A spec row's source is that one property's spec.
    pub fn stored_source(&self, kind: Kind, name: &str) -> Result<Option<String>, Diagnostic> {
        name_source(&self.conn, kind, name)
    }

    /// Every current name starting with `prefix`, sorted.
    pub fn ls(&self, prefix: &str) -> Result<Vec<Item>, Diagnostic> {
        let view = load_view(&self.conn, &[])?;
        let mut out = Vec::new();
        for kind in Kind::ALL {
            for (n, m) in names(&self.conn, kind)? {
                if n.starts_with(prefix) {
                    out.push(self.item(&view, m, kind, Some(n))?);
                }
            }
        }
        out.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(out)
    }

    /// `ls` with the default hiding of spec §7 (plan D19).
    pub fn list(&self, l: &crate::libs::Listing) -> Result<Vec<Item>, Diagnostic> {
        Ok(self
            .ls(&l.prefix)?
            .into_iter()
            .filter(|i| l.shows(i.kind, &i.name))
            .collect())
    }

    /// `find` limited to the names `l` shows.
    pub fn find_in(&self, pattern: &str, l: &crate::libs::Listing) -> Res<Vec<Item>> {
        Ok(self
            .find(pattern)?
            .into_iter()
            .filter(|i| l.shows(i.kind, &i.name))
            .collect())
    }

    pub fn dependents(&self, name: &str) -> Result<Vec<Item>, Diagnostic> {
        let (_, m, _) = self.lookup(name)?;
        let view = load_view(&self.conn, &[])?;
        self.items_sorted(&view, dependents(&self.conn, m)?)
    }

    pub fn dependencies(&self, name: &str) -> Result<Vec<Item>, Diagnostic> {
        let (_, m, _) = self.lookup(name)?;
        let view = load_view(&self.conn, &[])?;
        self.items_sorted(&view, dependencies(&self.conn, m)?)
    }

    pub fn history(&self, name: &str) -> Result<Vec<LogEntry>, Diagnostic> {
        log(&self.conn, name)
    }

    /// Current definitions whose type can be instantiated to `pattern`, one item per matching
    /// name, sorted by name. Leading `forall`s on the pattern are ignored, so a printed type can
    /// be used as a pattern; a nested `forall` is an error. The pattern's type variables are
    /// rigid, but they can be flagged first-order, as annotation variables are, so `(-> a String)`
    /// matches a definition that needs a first-order `a`. Built-ins are not searched.
    pub fn find(&self, pattern: &str) -> Res<Vec<Item>> {
        let mut pat = parse_type(pattern).map_err(one)?;
        while let SType::Forall(_, body) = pat {
            pat = *body;
        }
        let view = load_view(&self.conn, &[]).map_err(one)?;
        let vars = var_kinds(&pat);
        let path = AstPath::root("pattern");
        if let Some((v, _)) = vars
            .iter()
            .find(|(v, k)| *k == VarKind::Type && vars.contains(&(v.clone(), VarKind::Row)))
        {
            return Err(one(Diagnostic::new(
                "type.kind_mismatch",
                format!("`{v}` is used both as a type and as an effect row"),
            )
            .at_path(&path)));
        }
        // The pattern's type and row variables are rigid; an arrow written without `!` matches
        // any effects.
        let convert = |tvs: &mut Tvs| -> Result<Ty, Diagnostic> {
            let skolems: Vec<(String, Ty, VarKind)> = vars
                .iter()
                .map(|(v, k)| {
                    let t = match k {
                        VarKind::Type => tvs.fresh_skolem(v),
                        VarKind::Row => tvs.fresh_row_skolem(v),
                    };
                    (v.clone(), t, *k)
                })
                .collect();
            let lookup = |n: &str, k: VarKind| {
                skolems
                    .iter()
                    .find(|(v, _, j)| v == n && *j == k)
                    .map(|(_, t, _)| t.clone())
            };
            let mut hole = || tvs.fresh_row(1);
            convert_type(&view.env, &pat, &lookup, &mut hole, &path)
        };
        convert(&mut Tvs::new()).map_err(one)?;
        let mut out = Vec::new();
        for (name, m) in names(&self.conn, Kind::Term).map_err(one)? {
            let Some(scheme) = view.env.globals.get(&name) else {
                continue;
            };
            let mut tvs = Tvs::new();
            let pat_ty = convert(&mut tvs).map_err(one)?;
            let (inst, _) = tvs.instantiate(scheme, 1);
            if tvs.unify(&view.env, &inst, &pat_ty).is_ok() {
                out.push(self.item(&view, m, Kind::Term, Some(name)).map_err(one)?);
            }
        }
        Ok(out)
    }

    /// Current names with a note containing `text` (case-sensitive), sorted by name. Each item
    /// lists the matching note ids in `matched_notes`; note text is not returned.
    pub fn find_notes(&self, text: &str) -> Result<Vec<Item>, Diagnostic> {
        if text.is_empty() {
            return Err(Diagnostic::new(
                "notes.empty",
                "the text to search notes for is empty",
            ));
        }
        let view = load_view(&self.conn, &[])?;
        let mut out = Vec::new();
        for (kind, name, ids) in notes::matching(&self.conn, text)? {
            let m = get_name(&self.conn, kind, &name)?
                .ok_or_else(|| internal(format!("notes on `{name}`, which is not bound")))?;
            let mut item = self.item(&view, m, kind, Some(name))?;
            item.matched_notes = ids;
            out.push(item);
        }
        Ok(out)
    }

    /// Names that need work: those an update left broken (stored), then those the checks
    /// implicate (derived from cached results; see `check_todos`).
    pub fn todo(&self) -> Result<Vec<TodoItem>, Diagnostic> {
        let mut out: Vec<TodoItem> = todos(&self.conn)?
            .into_iter()
            .map(|(kind, name, reason)| TodoItem { kind, name, reason })
            .collect();
        out.extend(self.check_todos()?);
        out.extend(crate::locks::drift_todos(&self.conn)?);
        Ok(out)
    }

    /// Every current name with its source as `view` shows it (a `(namespace …)` header and short
    /// names): data types, terms, laws, assumptions, then specs (one form per specified
    /// definition), each sorted by name. Names under a mounted library (for a spec, its target)
    /// are left out: export writes each library as a bundle instead (plan D16). Fails with
    /// `export.todo_pending` while todo has entries, because those names point at old, unnamed
    /// members that source text cannot express.
    pub fn sources(&self) -> Result<Vec<Source>, Diagnostic> {
        let pending = todos(&self.conn)?;
        if !pending.is_empty() {
            let names: Vec<String> = pending.iter().map(|(_, n, _)| format!("`{n}`")).collect();
            return Err(Diagnostic::new(
                "export.todo_pending",
                format!("these names still need work: {}", names.join(", ")),
            )
            .hint("fix or update them (see `todo`), then export again"));
        }
        let scope = Scope::from_env(&load_view(&self.conn, &[])?.env);
        let mounted = crate::libs::mounted_filter(&self.conn)?;
        let mut out = Vec::new();
        for kind in [Kind::Data, Kind::Term, Kind::Law, Kind::Assumption] {
            for (name, _) in names(&self.conn, kind)? {
                if mounted(&name) {
                    continue;
                }
                let source = display_form(&self.conn, &scope, kind, &name)?;
                out.push(Source { kind, name, source });
            }
        }
        let mut targets: Vec<String> = names(&self.conn, Kind::Spec)?
            .iter()
            .map(|(n, _)| spec_target(n).to_string())
            .filter(|t| !mounted(t))
            .collect();
        targets.sort_unstable();
        targets.dedup();
        for t in targets {
            if let Some(source) = spec_display(&self.conn, &scope, &t)? {
                out.push(Source {
                    kind: Kind::Spec,
                    name: t,
                    source,
                });
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::locks::{LockState, all_locks};

    /// `rename_namespace` won't create a namespaced name ending in a built-in one, even from a
    /// name that predates the check.
    #[test]
    fn rename_namespace_refuses_a_reserved_destination() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(namespace old)\n(def f (fn (x) x))").unwrap();
        let m = get_name(&c.conn, Kind::Term, "old.f").unwrap().unwrap();
        set_name(
            &c.conn,
            Kind::Term,
            "old.print",
            Some((m, "(def old.print (fn (x) x))")),
            "test",
        )
        .unwrap();
        let ds = c.rename_namespace("old", "new").unwrap_err();
        assert_eq!(ds[0].code, "resolve.reserved_name", "{ds:?}");
        assert!(c.view("old.f").is_ok());
    }

    /// A drifted lock whose row is gone stays where it is with its approved source, as `rename`
    /// leaves one, and doesn't stop the namespace moving; live locked spec rows move.
    #[test]
    fn rename_namespace_leaves_a_lock_whose_row_is_gone() {
        let open = || {
            let mut c = Codebase::open_in_memory().unwrap();
            c.define(
                "(namespace geo)\n(def f (fn (x) x))\n\
                 (spec f : (-> Int Int) (prop p (fn (x) (eq (f x) x))) (prop q (fn (x) (eq (f (f x)) x))))\n\
                 (law k (fn (x) (eq (f x) x)))",
            )
            .unwrap();
            c.lock("geo.f").unwrap();
            c.lock("geo.k").unwrap();
            set_name(&c.conn, Kind::Spec, "geo.f/q", None, "test").unwrap();
            set_name(&c.conn, Kind::Law, "geo.k", None, "test").unwrap();
            c
        };
        let gone = |c: &Codebase| -> Vec<(Kind, String, String)> {
            all_locks(&c.conn)
                .unwrap()
                .into_iter()
                .filter(|l| l.name == "geo.f/q" || l.name == "geo.k")
                .map(|l| (l.kind, l.name, l.source))
                .collect()
        };
        let mut single = open();
        let before = gone(&single);
        assert_eq!(before.len(), 2, "{before:?}");
        single.rename(Kind::Term, "geo.f", "geo.g").unwrap();
        assert_eq!(gone(&single), before);
        let mut c = open();
        c.rename_namespace("geo", "shapes").unwrap();
        assert_eq!(gone(&c), before);
        assert_eq!(
            c.lock_state(Kind::Spec, "shapes.f/p").unwrap(),
            Some(LockState::Locked)
        );
    }

    /// A law moving onto a name that only a stale lock (its row gone) still holds doesn't
    /// inherit that lock, as a renamed spec row doesn't.
    #[test]
    fn rename_namespace_clears_a_stale_law_lock_at_the_destination() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(namespace shapes)\n(law k (fn (x) (eq x x)))")
            .unwrap();
        c.lock("shapes.k").unwrap();
        set_name(&c.conn, Kind::Law, "shapes.k", None, "test").unwrap();
        assert_eq!(
            c.lock_state(Kind::Law, "shapes.k").unwrap(),
            Some(LockState::Drifted)
        );
        c.define("(namespace geo)\n(law k (fn (x) (eq (+ x 0) x)))")
            .unwrap();
        c.rename_namespace("geo", "shapes").unwrap();
        assert!(get_name(&c.conn, Kind::Law, "shapes.k").unwrap().is_some());
        assert_eq!(c.lock_state(Kind::Law, "shapes.k").unwrap(), None);
        assert!(all_locks(&c.conn).unwrap().is_empty());
    }

    /// `sources` lists every current name with its source as `view` shows it, data types first,
    /// each kind sorted by name, and refuses while todo has entries.
    #[test]
    fn sources_lists_names_and_refuses_todo() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(data (Box a) (MkBox a))\n(def g (f 1))\n(def f (fn (x) (MkBox x)))")
            .unwrap();
        let s = c.sources().unwrap();
        let keys: Vec<(Kind, &str)> = s.iter().map(|s| (s.kind, s.name.as_str())).collect();
        assert_eq!(
            keys,
            vec![(Kind::Data, "Box"), (Kind::Term, "f"), (Kind::Term, "g")]
        );
        assert!(s[0].source.starts_with("(data (Box a)"), "{}", s[0].source);
        assert!(s[1].source.starts_with("(def f "), "{}", s[1].source);
        // A type-changing update leaves `g` in todo.
        c.update("f", "(def f (fn (x) x))").unwrap();
        let d = c.sources().unwrap_err();
        assert_eq!(d.code, "export.todo_pending");
        assert!(d.message.contains("`g`"), "{}", d.message);
    }

    /// Past the cap on group moves, an update fails with `store.update_cycle`, names the names
    /// that moved most, and changes nothing.
    #[test]
    fn too_many_moves_fail_and_roll_back() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define("(def a 1)\n(def b (+ a 1))\n(def c (+ b 1))\n(def d (+ c 1))")
            .unwrap();
        let before = c.ls("").unwrap();
        let ds = c.update_capped("a", "(def a 2)", Some(2)).unwrap_err();
        assert_eq!(ds[0].code, "store.update_cycle");
        assert!(ds[0].message.contains("`b` (once)"), "{}", ds[0].message);
        assert_eq!(c.ls("").unwrap(), before);
        assert_eq!(c.history("a").unwrap().len(), 1);
        assert!(c.todo().unwrap().is_empty());
        // The real cap leaves room for this.
        let u = c.update_capped("a", "(def a 2)", None).unwrap();
        assert_eq!(u.moved.len(), 4);
    }
}
