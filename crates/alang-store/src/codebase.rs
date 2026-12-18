//! The codebase: a SQLite file of content-addressed definitions with a mutable namespace.

use std::collections::{HashMap, HashSet, VecDeque};
use std::path::Path;
use std::time::Duration;

use alang_syntax::{
    AssumeDecl, AstPath, ConformsDecl, CtorDecl, Diagnostic, Directives, EffectLawDecl, Expr, Form,
    TopLevel, Type as SType, is_ctor_name, is_valid_symbol, is_var_name, last_segment,
    namespace_of, parse_batch, parse_forms, parse_program, parse_type, prop_name, segments,
    split_effect_laws,
};
use alang_types::{
    BUILTIN_TYPES, Checked, Env, Tvs, Ty, VarKind, ViaChecks, check_program_with, convert_type,
    type_text, var_kinds,
};
use rusqlite::Connection;

use crate::batch::{HashError, HashedBatch, hash_batch};
use crate::context::EvalContext;
use crate::db::*;
use crate::decode::{decode_data_group, decode_effect, decode_term_group};
use crate::effect::load_effect;
use crate::hash::Hash;
use crate::hir::{HData, HDef};
use crate::laws::{
    clear_pending, conformance_rows, conformances_of, effect_law_rows, effect_with_laws, laws_of,
    pending_conformances, rename_pending, rename_pending_effect, set_pending,
};
use crate::libs::{all_libs, refuse_mount_overlap, refuse_read_only, refuse_read_only_in};
use crate::locks::{
    lock_source, refuse_locked_changes, refuse_locked_drops, refuse_locked_rename,
    refuse_locked_target_rename, rename_lock, set_lock_source,
};
use crate::notes;
use crate::props::{
    PreparedProp, bind_prop, check_prop_names, check_updated_rows, conformance_clash,
    conformed_laws, prepare_props, prop_part, shown_prop_type, spec_display, spec_rows,
    spec_target, store_prop, stored_prop_form,
};
use crate::refs::{
    data_effect_refs, data_refs, effect_member, effect_refs, erase_rows, normalize_data,
    normalize_effect, normalize_scheme, term_effect_refs, term_refs,
};
use crate::rename::{effect_renamer, rename_in_prop, rename_term, rename_type};
use crate::resolve::{
    Resolver, Scope, batch_opaque, binder_names, display_source, display_source_in, print_in,
    qualify_binders, reserved,
};
use crate::suggest_name;
use crate::view::{
    View, current_name, def_scheme, load_data_group, load_term_group, load_view, member_name,
    unnamed,
};
use crate::walk::{Site, map_form, map_top};

pub struct Codebase {
    pub(crate) conn: Connection,
    /// Import mode (plan A12): see [`Codebase::set_lenient_import`].
    pub(crate) lenient: bool,
    /// While a library operation (install, upgrade, remove, unmount) holds its own via `Watch`
    /// (`libs::watching_libs`): the data members that watch covers. The batches it defines
    /// through `define` watch only their other data members, those with no current name when
    /// the operation began (A1.4); comparing the rest there would see names the operation
    /// unbound, or rank names by mounts not yet final. Propagation's batches (after the libs
    /// rows are final) keep their full watch.
    pub(crate) lib_watch: Option<std::collections::HashSet<MemberRef>>,
}

/// A bare-token `find` from one view load ([`Codebase::find_bare_in`]).
#[derive(Debug, Clone)]
pub struct BareFind {
    /// The type search's answer, when asked for: the items `l` shows and the builtins.
    pub typed: Option<Res<(Vec<Item>, Vec<Builtin>)>>,
    /// The builtins whose name contains the pattern, by name.
    pub named: Vec<Builtin>,
}

/// The builtins of `view` whose name contains `needle` (case-sensitive), by name.
fn builtins_named_in(view: &View, needle: &str) -> Vec<Builtin> {
    view.env
        .builtins
        .iter()
        .filter(|(n, _)| n.contains(needle))
        .map(|(n, s)| Builtin::new(n, s))
        .collect()
}

/// A builtin that `find` matched (DX1 §3): it has no hash and lives in no namespace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Builtin {
    pub name: String,
    /// Its type as `type_text` prints it.
    pub type_text: String,
}

impl Builtin {
    fn new(name: &str, scheme: &alang_types::Scheme) -> Builtin {
        Builtin {
            name: name.to_string(),
            type_text: type_text(&scheme.to_surface()),
        }
    }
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
    /// The annotated definitions with an arrow written without `!` whose stored type has a
    /// non-empty row there: the row came from inference (Q1). Unannotated ones are never here.
    pub effects_inferred: Vec<String>,
    /// Warnings about what was defined, which never fail the define: `effect.main_unhandled`
    /// for a `main` (any name whose last segment is `main`) that build and eval would refuse
    /// because it performs a user effect no handler handles (Q1).
    pub warnings: Vec<Diagnostic>,
    /// The names this defined that wait for holes to be filled (TH1): `type.hole` for one with
    /// holes, `type.hole_dependency` for one that reaches such a definition. They are stored,
    /// and in `todo`.
    pub todo: Vec<TodoItem>,
}

/// The definitions in `code` with an annotation, and the annotation as written: what
/// `effects_inferred` compares with the stored types once checked.
fn annotations(code: &[TopLevel]) -> Vec<(String, SType)> {
    code.iter()
        .filter_map(|f| match f {
            TopLevel::Def(d) => d.ann.clone().map(|a| (d.name.clone(), a)),
            _ => None,
        })
        .collect()
}

/// The names of `anns` (from `annotations`) that `row_widened` says got a row from inference,
/// in the type `items` (the stored versions) give them: `Defined::effects_inferred`.
fn effects_inferred(anns: Vec<(String, SType)>, items: &[Item]) -> Vec<String> {
    anns.into_iter()
        .filter(|(name, ann)| {
            items
                .iter()
                .find(|i| i.kind == Kind::Term && &i.name == name)
                .and_then(|i| parse_type(&i.type_text).ok())
                .is_some_and(|t| row_widened(ann, &t))
        })
        .map(|(name, _)| name)
        .collect()
}

/// Whether `ann` (as written) leaves out `!` on an arrow whose result in `actual` (the stored
/// type) has a non-empty row: the row came from inference (Q1). A row that is only a row
/// variable (no labels, a tail) doesn't count: that is effect polymorphism, not a concrete
/// effect. Shapes that differ compare false (the stored type may print an arrow another way):
/// no mark. A known miss: a curried annotation like `(-> Int (-> Int Int))` stored uncurried
/// as `(-> Int Int (! [exn] Int))` differs in shape, so it isn't marked.
fn row_widened(ann: &SType, actual: &SType) -> bool {
    use SType::*;
    fn strip(t: &SType) -> &SType {
        match t {
            Forall(_, b) => b,
            t => t,
        }
    }
    // A result's type under its row, if it has one.
    fn under(t: &SType) -> &SType {
        match t {
            Eff(_, b) => b,
            t => t,
        }
    }
    match (strip(ann), strip(actual)) {
        (Fun(xs, r), Fun(ys, s)) if xs.len() == ys.len() => {
            let here =
                !matches!(**r, Eff(..)) && matches!(&**s, Eff(row, _) if !row.labels.is_empty());
            here || row_widened(under(r), under(s))
                || xs.iter().zip(ys).any(|(a, b)| row_widened(a, b))
        }
        (Con(n, xs), Con(m, ys)) if n == m && xs.len() == ys.len() => {
            xs.iter().zip(ys).any(|(a, b)| row_widened(a, b))
        }
        _ => false,
    }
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
    /// For a definition whose own type changed: its type before and after (A1 R3.2); `None`
    /// otherwise.
    pub old_type: Option<String>,
    pub new_type: Option<String>,
}

/// A todo name that code reaches (A1 §2.1): its kind, name and stored todo reason.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stale {
    pub kind: Kind,
    pub name: String,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TodoItem {
    pub kind: Kind,
    pub name: String,
    pub reason: String,
    /// For a `type.hole` entry, its holes' reports (TH1); empty otherwise.
    pub holes: Vec<crate::holes::HoleInfo>,
    /// `patch` arguments that clear this entry, for an unambiguous repair (W1b §3). Computed
    /// when the entry is reported, never stored.
    pub fix: Option<alang_syntax::PatchFix>,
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
    /// As `Defined::effects_inferred`, for the updated form.
    pub effects_inferred: Vec<String>,
    /// As `Defined::warnings`: `effect.main_unhandled` for the updated `main`, or a `main` the
    /// update moved.
    pub warnings: Vec<Diagnostic>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Viewed {
    pub item: Item,
    pub source: String,
    /// A summary of the current name's notes, if it has any. The text is never included.
    pub notes: Option<crate::notes::NoteSummary>,
    /// For a current definition with a spec, the spec as `spec_source` shows it.
    pub spec: Option<String>,
    /// For a current term with holes, their reports, spans in `source` (TH1); empty otherwise.
    pub holes: Vec<crate::holes::HoleInfo>,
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

pub(crate) fn one(d: Diagnostic) -> Vec<Diagnostic> {
    vec![d]
}

/// `store.update_mismatch`: an update's (or a session redefinition's) source for `name`
/// defines `found` instead.
pub(crate) fn update_mismatch(name: &str, found: &str) -> Diagnostic {
    Diagnostic::new(
        "store.update_mismatch",
        format!("the source defines `{found}`, not `{name}`"),
    )
    .at_path(&AstPath::root(name))
}

pub(crate) fn kind_of(f: &TopLevel) -> Kind {
    match f {
        TopLevel::Data(_) => Kind::Data,
        TopLevel::Effect(_) => Kind::Effect,
        TopLevel::Def(_) => Kind::Term,
    }
}

/// `effect (State s)`: how `ls` shows an effect (H19), with the parameter names its source
/// declares (hashes don't keep them).
fn effect_head(name: &str, params: &[String]) -> String {
    if params.is_empty() {
        format!("effect {name}")
    } else {
        format!("effect ({name} {})", params.join(" "))
    }
}

/// The parameter names `form` (an effect) declares.
fn effect_params(form: &TopLevel) -> Vec<String> {
    match form {
        TopLevel::Effect(e) => e.params.clone(),
        TopLevel::Data(_) | TopLevel::Def(_) => Vec::new(),
    }
}

fn hash_error(e: HashError, forms: &[TopLevel]) -> Diagnostic {
    match e {
        HashError::DuplicateEffect { names } => {
            // At the later of the two that the batch defines, else at the batch's first form.
            let at = forms
                .iter()
                .rev()
                .find(|f| names.iter().any(|n| n == f.name()))
                .or(forms.first())
                .map_or("", |f| f.name());
            duplicate_effect(&names).at_path(&AstPath::root(at))
        }
        e => internal(format!("{e:?}")),
    }
}

/// `store.duplicate_effect` (H25): two effect names, sorted, that are one effect by content.
fn duplicate_effect(names: &[String; 2]) -> Diagnostic {
    Diagnostic::new(
        "store.duplicate_effect",
        format!(
            "effects `{}` and `{}` are the same effect by content",
            names[0], names[1]
        ),
    )
    .hint(crate::batch::DUPLICATE_EFFECT_HINT)
}

fn data_head(name: &str, params: usize) -> String {
    if params == 0 {
        name.to_string()
    } else {
        let ps: Vec<String> = (0..params).map(alang_types::letter_name).collect();
        format!("({name} {})", ps.join(" "))
    }
}

/// `data_head` followed by the type's options, the via names relative to the type's namespace
/// as its source writes them (A13): `geo.Shape (opaque) (generate-via shape-of)`.
fn data_text(name: &str, params: usize, o: &crate::hir::HOptions) -> String {
    let mut out = data_head(name, params);
    if o.opaque {
        out.push_str(" (opaque)");
    }
    for role in alang_types::ViaRole::ALL {
        if let Some(r) = crate::via::rel(o, role) {
            out.push_str(&format!(" ({} {r})", role.option()));
        }
    }
    out
}

/// The options of a checked type, relative to its namespace, as they are hashed.
fn info_options(d: &alang_types::DataInfo) -> crate::hir::HOptions {
    let rel = |f: &Option<String>| {
        f.as_deref().map(|f| {
            crate::libs::relative(namespace_of(&d.name), f)
                .unwrap_or(f)
                .to_string()
        })
    };
    crate::hir::HOptions {
        opaque: d.opaque,
        generate_via: rel(&d.generate_via),
        canonical_via: rel(&d.canonical_via),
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
        if kind == Kind::Effect {
            let (_, hash, _) = self
                .batch
                .effect_groups
                .iter()
                .find(|(n, ..)| n == name)
                .expect("the batch defines this effect");
            return MemberRef {
                hash: *hash,
                idx: 0,
            };
        }
        let names = match kind {
            Kind::Data => &self.batch.data_names,
            Kind::Term | Kind::Spec | Kind::Law | Kind::Assumption => &self.batch.term_names,
            Kind::Effect => unreachable!("handled above"),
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

    /// `` `f` has 1 hole: ?1 : Int ``: the checker's reports of `name`'s holes (TH1). Every
    /// term the batch binds was checked in it; should one not be, the entry still says what
    /// waits, without the list.
    fn hole_summary(&self, name: &str) -> String {
        let d = self.checked.defs.iter().find(|d| d.name == name);
        debug_assert!(d.is_some(), "`{name}` was not checked in its batch");
        match d {
            Some(d) => crate::holes::summary(name, &d.holes),
            None => format!("`{name}` has holes"),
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
            type_text: match self.checked.env.data(n) {
                Some(d) => data_text(n, d.params.len(), &info_options(d)),
                None => data_head(n, 0),
            },
            notes: 0,
            matched_notes: Vec::new(),
        });
        let effects = self.batch.effect_groups.iter().map(|(n, h, _)| Item {
            kind: Kind::Effect,
            name: n.clone(),
            hash: *h,
            idx: 0,
            type_text: effect_head(
                n,
                &self
                    .forms
                    .iter()
                    .find(|f| f.name() == n)
                    .map(effect_params)
                    .unwrap_or_default(),
            ),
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
        data.chain(effects).chain(terms).collect()
    }
}

/// Checks and hashes `forms` against the current namespace minus the names they define.
pub(crate) fn prepare(conn: &Connection, forms: Vec<TopLevel>) -> Res<Prepared> {
    prepare_assuming(conn, forms, &[])
}

/// `prepare`, with the definitions `assumed` (in the batch or stored) taken to terminate, as
/// the batch's `(assume-total …)` forms say (plan A11).
fn prepare_assuming(conn: &Connection, forms: Vec<TopLevel>, assumed: &[String]) -> Res<Prepared> {
    prepare_via(conn, forms, assumed, false)
}

/// `prepare` for an update of data types: their options are not checked here, since their
/// stored via functions are still typed at the old types. The update checks them once
/// propagation has moved the functions (`via::revalidate_moved`).
fn prepare_data_update(conn: &Connection, forms: Vec<TopLevel>) -> Res<Prepared> {
    prepare_via(conn, forms, &[], true)
}

/// `prepare_assuming`, without the data options' checks when `defer_via`.
fn prepare_via(
    conn: &Connection,
    forms: Vec<TopLevel>,
    assumed: &[String],
    defer_via: bool,
) -> Res<Prepared> {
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
    // The data types' via functions come with the code, so their options are checked in the
    // code pass, as the batch's declarations (A1).
    let staged = match check_program_with(&view.env, &data, ViaChecks::Defer) {
        Ok(cd) => hash_batch(&cd, &data, &view).ok().map(|hd| (cd, hd)),
        Err(_) => None,
    };
    let Some((checked_data, hashed_data)) = staged else {
        let via = if defer_via {
            ViaChecks::Defer
        } else {
            ViaChecks::Declared(&[])
        };
        let checked = check_program_with(&view.env, &forms, via)
            .map_err(|ds| crate::resolve::with_std_hints(&view.env, ds))?;
        let batch = hash_batch(&checked, &forms, &view).map_err(|e| one(hash_error(e, &forms)))?;
        return Ok(Prepared {
            forms,
            checked,
            batch,
        });
    };
    let mounts = crate::view::mounts(conn).map_err(one)?;
    // Diagnostics about the code name a shared type by its canonical name.
    crate::view::share_data(&mut view, checked_data.env, &hashed_data, &mounts);
    let declared: Vec<String> = data.iter().map(|f| f.name().to_string()).collect();
    let via = if defer_via {
        ViaChecks::Defer
    } else {
        ViaChecks::Declared(&declared)
    };
    let checked = check_program_with(&view.env, &code, via)
        .map_err(|ds| crate::resolve::with_std_hints(&view.env, ds))?;
    let mut batch = hash_batch(&checked, &code, &view).map_err(|e| one(hash_error(e, &forms)))?;
    batch.data_names = hashed_data.data_names;
    batch.data_groups = hashed_data.data_groups;
    Ok(Prepared {
        forms,
        checked,
        batch,
    })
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
    for (_, h, bytes) in &p.batch.effect_groups {
        if group(conn, h)?.is_none() {
            errs.extend(decode_effect(bytes).err());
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
    // An effect is its own group of one member (H11). Twins (H25) share it: the member row
    // keeps the first name it was stored under, as for any shared member.
    for ((name, h, bytes), e) in p.batch.effect_groups.iter().zip(&p.batch.effect_hir) {
        insert_group(conn, Kind::Effect, h, bytes)?;
        let m = MemberRef { hash: *h, idx: 0 };
        insert_member(
            conn,
            m,
            &MemberRow {
                kind: Kind::Effect,
                display_name: name.clone(),
                source: p.source_of(name),
                first_order: false,
            },
        )?;
        let refs = effect_refs(e, *h);
        for r in refs
            .members
            .into_iter()
            .chain(refs.effects.into_iter().map(effect_member))
        {
            if r != m {
                insert_dep(conn, m, r)?;
            }
        }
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
        let d = &g.members[*i as usize];
        let effects = data_effect_refs(d, *h).into_iter().map(effect_member);
        for r in data_refs(d, *h).into_iter().chain(effects) {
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
        let d = &g.members[*i as usize];
        let effects = term_effect_refs(d, *h).into_iter().map(effect_member);
        for r in term_refs(d, *h).into_iter().chain(effects) {
            if r != m {
                insert_dep(conn, m, r)?;
            }
        }
    }
    // Which members hold or reach holes (TH1), group by group in dependency order, so each
    // group's dependencies have their rows already.
    for g in &p.batch.data_groups {
        let deps: Vec<Vec<MemberRef>> = g
            .members
            .iter()
            .map(|d| data_refs(d, g.hash).into_iter().collect())
            .collect();
        crate::holes::record_group(
            conn,
            deps.iter().enumerate().map(|(i, ds)| {
                let m = MemberRef {
                    hash: g.hash,
                    idx: i as u32,
                };
                (m, 0, ds.as_slice())
            }),
        )?;
    }
    for g in &p.batch.term_groups {
        let deps: Vec<Vec<MemberRef>> = g
            .members
            .iter()
            .map(|d| term_refs(d, g.hash).into_iter().collect())
            .collect();
        crate::holes::record_group(
            conn,
            g.members.iter().zip(&deps).enumerate().map(|(i, (d, ds))| {
                let m = MemberRef {
                    hash: g.hash,
                    idx: i as u32,
                };
                (m, d.body.hole_count(), ds.as_slice())
            }),
        )?;
    }
    Ok(())
}

/// Points every name the batch defines at its new member, clearing its todo entry.
///
/// A name that already points at its new member with the same source is a no-op: its todo entry
/// is still cleared, but nothing is logged and no `Moved` is reported for it. Propagation
/// relies on this to tell real moves from re-checks that changed nothing.
pub(crate) fn bind(conn: &Connection, p: &Prepared, cause: &str) -> DbResult<Vec<Moved>> {
    bind_watched(conn, p, cause, None)
}

/// `bind`, under a library operation's watch (`Codebase::lib_watch`) when `outer` is set: then
/// only the batch's data members `outer` does not cover are watched here, with no via terms.
/// Such a member had no current name when the operation began, so its via names resolved to
/// nothing, and comparing right after this bind is what the operation's watch cannot do.
pub(crate) fn bind_watched(
    conn: &Connection,
    p: &Prepared,
    cause: &str,
    outer: Option<&std::collections::HashSet<MemberRef>>,
) -> DbResult<Vec<Moved>> {
    let mut out = Vec::new();
    let all = p
        .batch
        .data_names
        .iter()
        .map(|(n, h, i)| (Kind::Data, n, *h, *i))
        .chain(
            p.batch
                .effect_groups
                .iter()
                .map(|(n, h, _)| (Kind::Effect, n, *h, 0)),
        )
        .chain(
            p.batch
                .term_names
                .iter()
                .map(|(n, h, i)| (Kind::Term, n, *h, *i)),
        );
    // The batch's data members, old and new, and the types naming its terms as via functions:
    // rebinding can change what their via names mean (A1.4).
    let mut data = Vec::new();
    for (n, h, i) in &p.batch.data_names {
        data.push(MemberRef { hash: *h, idx: *i });
        data.extend(get_name(conn, Kind::Data, n)?);
    }
    let terms: Vec<&str> = p
        .batch
        .term_names
        .iter()
        .map(|(n, ..)| n.as_str())
        .collect();
    let watch = match outer {
        None => crate::via::Watch::before(conn, data, &terms)?,
        Some(covered) => {
            crate::via::Watch::before(conn, data.into_iter().filter(|m| !covered.contains(m)), &[])?
        }
    };
    for (kind, name, h, i) in all {
        let new = MemberRef { hash: h, idx: i };
        let old = get_name(conn, kind, name)?;
        let source = p.source_of(name);
        clear_todo(conn, kind, name)?;
        // Holes put a bound term back in todo (TH1); `store` recorded them and the deps.
        if kind == Kind::Term {
            crate::holes::mark(conn, kind, name, new, || p.hole_summary(name))?;
        }
        if old == Some(new) && name_source(conn, kind, name)?.as_deref() == Some(source.as_str()) {
            continue;
        }
        set_name(conn, kind, name, Some((new, &source)), cause)?;
        out.push(Moved {
            kind,
            name: name.clone(),
            old,
            new,
            old_type: None,
            new_type: None,
        });
    }
    watch.after(conn)?;
    Ok(out)
}

/// `resolve.opaque_ctor` for each of `forms` (full names, as now stored) that uses a
/// constructor of an opaque type its binder's namespace may not (A9): a rename moved the form
/// or the type. Checked against the names as they are after the rename.
fn refuse_opaque_moves(conn: &Connection, forms: &[Form]) -> Res<()> {
    if forms.is_empty() {
        return Ok(());
    }
    let scope = Scope::from_env(&load_view(conn, &[]).map_err(one)?.env);
    let errs: Vec<Diagnostic> = forms
        .iter()
        .flat_map(|f| crate::resolve::opaque_violations(&scope, f))
        .collect();
    if errs.is_empty() { Ok(()) } else { Err(errs) }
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
        if let TopLevel::Effect(e) = f {
            names.extend(e.ops.iter().map(|o| o.name.as_str()));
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

#[inline(never)]
fn no_such_hole(name: &str, hole: &str) -> Diagnostic {
    Diagnostic::new("store.no_such_hole", format!("`{name}` has no hole `{hole}`"))
        .at_path(&AstPath::root(name))
        .hint("`view` or `todo` lists a definition's holes: fill takes a hole's number (1, 2, …) or its name (acc for ?acc)")
}

/// The fewest hash digits a prefix may have (A1 Q6).
pub(crate) const MIN_PREFIX: usize = 8;

/// A hash reference as results print one: a hash or a hash prefix of at least `MIN_PREFIX`
/// lowercase hex digits, with or without a leading `#`, alone for member 0 of its group or as
/// `HASH:N` for member N. The hex part and the member index, or `None` when malformed.
pub(crate) fn hash_ref(s: &str) -> Option<(&str, u32)> {
    let bare = s.strip_prefix('#').unwrap_or(s);
    let (hex, idx) = match bare.split_once(':') {
        Some((h, i)) => (h, i.parse::<u32>().ok()?),
        None => (bare, 0),
    };
    let is_hex = (MIN_PREFIX..=64).contains(&hex.len())
        && hex.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'));
    is_hex.then_some((hex, idx))
}
/// The most candidates an ambiguous prefix lists (A1 Q6).
const MAX_CANDIDATES: usize = 10;

/// `MIN_PREFIX`, or one more than the longest prefix `hex` shares with any of `others`, capped
/// at 64.
fn needed_len(hex: &str, others: impl Iterator<Item = String>) -> usize {
    others
        .map(|o| {
            hex.bytes()
                .zip(o.bytes())
                .take_while(|(a, b)| a == b)
                .count()
                + 1
        })
        .fold(MIN_PREFIX, usize::max)
        .min(64)
}

/// The one hash in `found` (the hashes a prefix `query` matched, at most `MAX_CANDIDATES + 1`),
/// `None` when there are none, and `store.ambiguous` listing up to `MAX_CANDIDATES` of them,
/// each as `label` gives it, when there are several.
fn resolve_prefix(
    query: &str,
    found: &[Hash],
    label: impl Fn(&Hash) -> Result<String, Diagnostic>,
) -> Result<Option<Hash>, Diagnostic> {
    match found {
        [] => Ok(None),
        [h] => Ok(Some(*h)),
        _ => {
            let listed = found
                .iter()
                .take(MAX_CANDIDATES)
                .map(&label)
                .collect::<Result<Vec<_>, _>>()?;
            let more = if found.len() > MAX_CANDIDATES {
                ", and more"
            } else {
                ""
            };
            Err(Diagnostic::new(
                "store.ambiguous",
                format!(
                    "`{query}` matches several members: {}{more}",
                    listed.join(", ")
                ),
            )
            .at_path(&AstPath::root(query))
            .hint("use a longer prefix"))
        }
    }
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
    let forms = parse_program(&src).map_err(|ds| unparsable(kind, name, &ds))?;
    forms
        .into_iter()
        .next()
        .ok_or_else(|| internal("empty stored source"))
}

/// The current `(kind, name)` as `view` and export show it (namespaces spec §4 "Printing"): a
/// `(namespace …)` header and short names, resolved against `scope`. A spec row `target/prop`
/// shows its one property, under its target's namespace; an effect shows its law rows.
fn display_form(conn: &Connection, scope: &Scope, kind: Kind, name: &str) -> DbResult<String> {
    Ok(match kind {
        Kind::Data | Kind::Term => {
            display_source(scope, name, &Form::Top(stored_form(conn, kind, name)?))
        }
        Kind::Effect => display_source(scope, name, &Form::Top(effect_with_laws(conn, name)?)),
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
                // An effect's laws become rows of their own, whose effect resolves like any
                // type reference.
                match qualify_binders(&ns, split_effect_laws(b.forms)) {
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
    // A batch that declares an opaque type and uses it sees it (A9).
    let opaque: Vec<_> = batches
        .iter()
        .flat_map(|(_, d, forms)| batch_opaque(&scope, d, forms))
        .collect();
    scope.add_batch_opaque(opaque);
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
pub(crate) fn resolve_update(conn: &Connection, name: &str, source: &str) -> Res<Form> {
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
    let opaque = batch_opaque(&scope, &d, std::slice::from_ref(&form));
    scope.add_batch_opaque(opaque);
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
        Kind::Effect => {
            let o = load_effect(conn, old.hash)?;
            let n = p
                .batch
                .effect_groups
                .iter()
                .zip(&p.batch.effect_hir)
                .find(|((_, h, _), _)| *h == new.hash)
                .map(|(_, e)| e)
                .expect("group is in the batch");
            normalize_effect(&o, old.hash, map) == normalize_effect(n, new.hash, map)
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
            holes: Vec::new(),
            fix: None,
        });
    }
    Ok(())
}

/// Every member `p`'s groups refer to, effects included (as their member 0).
fn all_batch_refs(p: &Prepared) -> Vec<MemberRef> {
    let mut out = Vec::new();
    for g in &p.batch.data_groups {
        for m in &g.members {
            out.extend(data_refs(m, g.hash));
            out.extend(data_effect_refs(m, g.hash).into_iter().map(effect_member));
        }
    }
    for g in &p.batch.term_groups {
        for m in &g.members {
            out.extend(term_refs(m, g.hash));
            out.extend(term_effect_refs(m, g.hash).into_iter().map(effect_member));
        }
    }
    for ((_, h, _), e) in p.batch.effect_groups.iter().zip(&p.batch.effect_hir) {
        let refs = effect_refs(e, *h);
        out.extend(refs.members);
        out.extend(refs.effects.into_iter().map(effect_member));
    }
    out
}

/// The members `p`'s groups refer to outside themselves.
fn batch_refs(p: &Prepared) -> Vec<MemberRef> {
    let mut out = all_batch_refs(p);
    let own: HashSet<Hash> = p
        .batch
        .data_groups
        .iter()
        .map(|g| g.hash)
        .chain(p.batch.term_groups.iter().map(|g| g.hash))
        .chain(p.batch.effect_groups.iter().map(|(_, h, _)| *h))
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
    let n = names(conn, Kind::Data)?.len()
        + names(conn, Kind::Effect)?.len()
        + names(conn, Kind::Term)?.len();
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
    propagate_reviving(conn, moved, todo, cap, frozen, Vec::new(), &[])
}

/// `propagate`, first re-checking the groups `revive` (each a kind and some of the names bound
/// to one group): users of a library name that an upgrade removed and a later one restores.
/// They leave todo if they check, move if only their dependencies' members changed, and go to
/// todo with the usual reason otherwise; one that still names something unbound keeps its
/// todo entry as it is if its reason is a `lib.*` one (such as `lib.removed`), and gets the
/// fresh reason otherwise. `renames` map old members to the members that replace them (for the
/// type comparison) without re-checking the old members' other dependents.
pub(crate) fn propagate_reviving(
    conn: &Connection,
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
    cap: usize,
    frozen: &[String],
    revive: Vec<Group>,
    renames: &[(MemberRef, MemberRef)],
) -> DbResult<()> {
    let pairs: Vec<(MemberRef, MemberRef)> = moved
        .iter()
        .filter_map(|m| m.old.filter(|o| *o != m.new).map(|o| (o, m.new)))
        .collect();
    let mut map: HashMap<MemberRef, MemberRef> = pairs.iter().copied().collect();
    // The work list follows `moved`'s order, not the map's (which differs from one HashMap to
    // the next), so the order of the moves it reports is the same on every run: a dry-run
    // upgrade reports what the real one does.
    let mut seen = HashSet::new();
    let work = pairs
        .iter()
        .filter(|(o, _)| seen.insert(*o))
        .flat_map(|(o, _)| [(*o, false), (map[o], true)])
        .collect();
    for (o, n) in renames {
        map.entry(*o).or_insert(*n);
    }
    propagate_from(conn, revive, work, map, moved, todo, cap, frozen)
}

/// A kind and names bound to one group of that kind, re-checked together.
pub(crate) type Group = (Kind, Vec<(String, MemberRef)>);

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
        Vec::new(),
        work,
        HashMap::new(),
        moved,
        todo,
        move_cap(conn)?,
        &frozen,
    )
}

/// Re-checks the groups `groups` (each a kind and the names bound to one group), then the
/// dependents of whatever they move, as `propagate` does. A group that checks with its type
/// unchanged leaves todo; one that fails, or whose type changes, goes to todo with a fresh
/// reason, except that one still naming something unbound keeps a `lib.*` reason it has (as in
/// `propagate_reviving`: `lib.removed` says more). Names under a mount are never re-checked.
pub(crate) fn recheck_groups(
    conn: &Connection,
    groups: Vec<Group>,
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
) -> DbResult<()> {
    let frozen: Vec<String> = all_libs(conn)?.into_iter().map(|l| l.mount).collect();
    let groups = groups
        .into_iter()
        .map(|(k, mut ns)| {
            ns.retain(|(n, _)| !frozen.iter().any(|m| crate::libs::under(m, n)));
            (k, ns)
        })
        .collect();
    propagate_from(
        conn,
        groups,
        VecDeque::new(),
        HashMap::new(),
        moved,
        todo,
        move_cap(conn)?,
        &frozen,
    )
}

/// `propagate` from the groups `revive` (see `propagate_reviving`), then a work list of
/// `(member, whether only its dependents in todo are re-checked)`, with `map` from old members
/// to the new members that replace them.
#[allow(clippy::too_many_arguments)]
fn propagate_from(
    conn: &Connection,
    revive: Vec<Group>,
    mut work: VecDeque<(MemberRef, bool)>,
    mut map: HashMap<MemberRef, MemberRef>,
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
    cap: usize,
    frozen: &[String],
) -> DbResult<()> {
    let mut moves = 0usize;
    let mut counts: HashMap<(Kind, String), usize> = HashMap::new();
    let mut revive = revive.into_iter();
    // Propagation rebinds rows but never adds or removes one, so the names stay.
    let requires = crate::requires::requires_rows(conn)?;
    // The opaque constructors as the current names see them, rebuilt after a data type moves.
    let mut opaque_scope: Option<Scope> = None;
    loop {
        let (groups, todo_only, reviving) = if let Some(g) = revive.next() {
            (vec![Recheck::Group(g)], false, true)
        } else if let Some((changed, todo_only)) = work.pop_front() {
            let deps = dependents(conn, changed)?;
            (
                deps.into_iter().map(Recheck::Dependent).collect(),
                todo_only,
                false,
            )
        } else {
            break;
        };
        for g in groups {
            let (kind, mut group_names) = match g {
                Recheck::Group(g) => g,
                Recheck::Dependent(dep) => {
                    // Property groups are tagged apart from code (`prop_tag`), so a member's row
                    // kind is the kind of every name bound to its group.
                    let Some(row) = member(conn, dep)? else {
                        continue;
                    };
                    let mut group_names = names_pointing_to(conn, row.kind, &dep.hash)?;
                    group_names.retain(|(n, _)| !frozen.iter().any(|m| crate::libs::under(m, n)));
                    (row.kind, group_names)
                }
            };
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
            // Two effects this group's handlers tell apart that are now one (H25): re-checked,
            // it would run under the merged meaning, often with the same type.
            if let Some(names) = merged_effects(conn, &group_names, &map, moved)? {
                let d = duplicate_effect(&names);
                let reason = format!(
                    "{}; {}",
                    describe(std::slice::from_ref(&d)),
                    crate::batch::DUPLICATE_EFFECT_HINT
                );
                add_todo(conn, todo, kind, &group_names, &reason)?;
                continue;
            }
            // The checker does not apply the opaque rule (A9), which resolution does: a user of
            // a type that turned opaque, outside the type's namespace, goes to todo.
            if opaque_scope.is_none() {
                opaque_scope = Some(Scope::from_env(&load_view(conn, &[])?.env));
            }
            let scope = opaque_scope.as_ref().expect("just set");
            if kind.is_prop() {
                // Property rows are re-checked one by one, so each violator goes alone.
                if scope.has_opaque() {
                    let mut kept = Vec::new();
                    for (n, m) in group_names {
                        let form = stored_prop_form(conn, kind, &n)?;
                        let ds = crate::resolve::opaque_violations(scope, &form);
                        if ds.is_empty() {
                            kept.push((n, m));
                        } else {
                            add_todo(conn, todo, kind, &[(n, m)], &describe(&ds))?;
                        }
                    }
                    group_names = kept;
                }
                if !group_names.is_empty() {
                    recheck_props(conn, kind, &group_names, &requires, moved, todo)?;
                }
                continue;
            }
            let forms = group_names
                .iter()
                .map(|(n, _)| stored_form(conn, kind, n))
                .collect::<DbResult<Vec<_>>>()?;
            // A violating member stays in todo, and so does every member whose form mentions
            // one that stays (a recursive sibling): checked without it, it would bind to the
            // violator's old version. A twin with its own clean form still moves.
            let (group_names, forms) = if scope.has_opaque() {
                let (names, forms) = opaque_split(conn, todo, kind, scope, group_names, forms)?;
                if names.is_empty() {
                    continue;
                }
                (names, forms)
            } else {
                (group_names, forms)
            };
            // A data type's via functions move after it, so its options are checked once
            // propagation is done (`via::revalidate_moved`).
            let prepared = if kind == Kind::Data {
                prepare_data_update(conn, forms)
            } else {
                prepare(conn, forms)
            };
            match prepared {
                Err(ds) => {
                    if let Some(d) = ds.iter().find(|d| d.code == "internal") {
                        return Err(d.clone());
                    }
                    // A revived user that still names something unbound (another removed name)
                    // keeps a `lib.*` reason it has (`lib.removed` says more than the unbound
                    // name); any other reason may no longer apply, so it gets the fresh one.
                    let mut group_names = group_names;
                    if reviving && ds.iter().any(|d| d.code.starts_with("resolve.unknown_")) {
                        let mut fresh = Vec::new();
                        for (n, m) in group_names {
                            let reason = todo_entry_reason(conn, kind, &n)?;
                            if !reason.is_some_and(|r| r.starts_with("lib.")) {
                                fresh.push((n, m));
                            }
                        }
                        group_names = fresh;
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
                        if bound.iter().any(|mv| mv.kind == Kind::Data) {
                            opaque_scope = None;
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
                            Kind::Data | Kind::Effect => {
                                "its definition would change with the new definitions"
                            }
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
    // Every moved data type's options, against its via functions as they moved (A1.4); an
    // invalid result refuses the whole operation.
    crate::via::revalidate_moved(conn, moved, todo)
}

/// Names and the members they are bound to.
type Bound = Vec<(String, MemberRef)>;

/// Splits a re-checked code group by the opaque rule (A9): each name whose stored form uses an
/// opaque constructor its namespace may not goes to todo with that reason, then each name whose
/// form mentions one that went, with the reason of the one it mentions. Returns the rest, with
/// their forms.
fn opaque_split(
    conn: &Connection,
    todo: &mut Vec<TodoItem>,
    kind: Kind,
    scope: &Scope,
    names: Bound,
    forms: Vec<TopLevel>,
) -> DbResult<(Bound, Vec<TopLevel>)> {
    let mut held: HashMap<String, String> = HashMap::new();
    for f in &forms {
        let ds = crate::resolve::opaque_violations(scope, &Form::Top(f.clone()));
        if !ds.is_empty() {
            let reason: Vec<String> = ds
                .iter()
                .map(|d| describe(std::slice::from_ref(d)))
                .collect();
            held.insert(f.name().to_string(), reason.join("; "));
        }
    }
    if held.is_empty() {
        return Ok((names, forms));
    }
    loop {
        let mut more = Vec::new();
        for f in forms.iter().filter(|f| !held.contains_key(f.name())) {
            let mut via: Option<String> = None;
            let _ = map_top(f, &mut |site, n, _| {
                if matches!(site, Site::Term | Site::Type) && via.is_none() && held.contains_key(n)
                {
                    via = Some(n.to_string());
                }
                Ok(n.to_string())
            });
            if let Some(v) = via {
                let reason = format!("{} (in `{v}`, which `{}` depends on)", held[&v], f.name());
                more.push((f.name().to_string(), reason));
            }
        }
        if more.is_empty() {
            break;
        }
        held.extend(more);
    }
    let (mut kept, mut kept_forms) = (Vec::new(), Vec::new());
    for ((n, m), f) in names.into_iter().zip(forms) {
        match held.get(&n) {
            Some(reason) => add_todo(conn, todo, kind, &[(n, m)], reason)?,
            None => {
                kept.push((n, m));
                kept_forms.push(f);
            }
        }
    }
    Ok((kept, kept_forms))
}

/// Two effect names, sorted, whose effects a member of `group` depends on as different effects
/// but which are now one effect (H25): an update or upgrade made them structurally equal. The
/// group's source is unchanged, so a re-check would resolve both names to one effect, and a
/// handler for one would catch the other's operations.
///
/// An old effect dependency is followed through `map` (this propagation's moves), else to the
/// current binding of the name it was stored under once no name binds it (an earlier update's
/// twin, for a user still in todo). Its name is the effect name `moved` took from it, else a
/// name that binds it and did not move onto it, else the name it was stored under.
fn merged_effects(
    conn: &Connection,
    group: &[(String, MemberRef)],
    map: &HashMap<MemberRef, MemberRef>,
    moved: &[Moved],
) -> DbResult<Option<[String; 2]>> {
    let effect_moves = || moved.iter().filter(|mv| mv.kind == Kind::Effect);
    for (_, m) in group {
        let mut seen: HashMap<MemberRef, (MemberRef, String)> = HashMap::new();
        for e in dependencies(conn, *m)? {
            let Some(row) = member(conn, e)? else {
                continue;
            };
            if row.kind != Kind::Effect {
                continue;
            }
            let mut image = e;
            for _ in 0..=map.len() {
                match map.get(&image) {
                    Some(n) if *n != image => image = *n,
                    _ => break,
                }
            }
            let bound = names_pointing_to(conn, Kind::Effect, &image.hash)?;
            if bound.is_empty()
                && let Some(now) = get_name(conn, Kind::Effect, &row.display_name)?
            {
                image = now;
            }
            let name = match effect_moves().find(|mv| mv.old == Some(e)) {
                Some(mv) => mv.name.clone(),
                None => names_pointing_to(conn, Kind::Effect, &e.hash)?
                    .into_iter()
                    .map(|(n, _)| n)
                    .find(|n| {
                        !effect_moves().any(|mv| &mv.name == n && mv.new == e && mv.old != Some(e))
                    })
                    .unwrap_or(row.display_name),
            };
            match seen.get(&image) {
                Some((other, other_name)) if *other != e && *other_name != name => {
                    let mut names = [other_name.clone(), name];
                    names.sort();
                    return Ok(Some(names));
                }
                Some(_) => {}
                None => {
                    seen.insert(image, (e, name));
                }
            }
        }
    }
    Ok(None)
}

/// What `propagate_from` re-checks: the dependents of a member, or one given group.
enum Recheck {
    Dependent(MemberRef),
    Group(Group),
}

/// Why the property `name`, which failed to prepare with `ds`, goes to todo. An internal error
/// is raised instead.
fn todo_reason(conn: &Connection, kind: Kind, name: &str, ds: &[Diagnostic]) -> DbResult<String> {
    if let Some(d) = ds.iter().find(|d| d.code == "internal") {
        return Err(d.clone());
    }
    let mut reason = describe(ds);
    if ds
        .first()
        .is_some_and(|d| d.code == "spec.effectful_property")
    {
        reason.push_str(crate::props::locked_note(conn, kind, name)?);
    }
    Ok(reason)
}

/// Re-checks the properties (`kind` Spec or Law) bound to a member whose dependency moved.
/// Properties have no dependents, so their moves never propagate further. `requires` names the
/// current requires rows: a spec with any is re-checked whole, once per target (A3).
fn recheck_props(
    conn: &Connection,
    kind: Kind,
    group_names: &[(String, MemberRef)],
    requires: &HashSet<String>,
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
) -> DbResult<()> {
    let view = load_view(conn, &[])?;
    let mut whole: HashSet<&str> = HashSet::new();
    for (n, m) in group_names {
        if kind == Kind::Spec {
            let target = spec_target(n);
            if whole.contains(target) {
                continue;
            }
            if requires.iter().any(|r| spec_target(r) == target) {
                whole.insert(target);
                let rows = spec_rows(conn, target)?;
                recheck_spec(conn, &view, target, &rows, moved, todo)?;
                continue;
            }
        }
        let form = stored_prop_form(conn, kind, n)?;
        match prepare_props(conn, &view, &form, false) {
            Err(ds) => {
                let reason = todo_reason(conn, kind, n, &ds)?;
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

/// Re-checks the whole spec of `target` (its current `rows`), which has requires rows (A3):
/// every row that prepares binds (a move only when it changed); a row that fails, and every
/// guarded property of a spec whose requires row fails, goes to todo with the reason.
fn recheck_spec(
    conn: &Connection,
    view: &View,
    target: &str,
    rows: &[(String, MemberRef)],
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
) -> DbResult<()> {
    use crate::props::Row;
    let spec = crate::props::spec_form(conn, target)?
        .ok_or_else(|| internal(format!("`{target}` has spec rows but no spec")))?;
    let prepared = match crate::props::prepare_spec_rows(conn, view, &spec) {
        Ok(p) => p,
        // The spec's type no longer checks: every row goes to todo.
        Err(ds) => rows
            .iter()
            .map(|(n, _)| (n.clone(), Row::Failed(ds.clone())))
            .collect(),
    };
    for (n, row) in prepared {
        let Some((_, m)) = rows.iter().find(|(r, _)| *r == n) else {
            return Err(internal(format!("`{n}` is not a row of `{target}`")));
        };
        let at = [(n.clone(), *m)];
        let failed = match row {
            Row::Ok(p) => match &p.effectful {
                Some(d) => vec![d.clone()],
                None => {
                    store_prop(conn, &p)?;
                    todo.retain(|t| !(t.kind == Kind::Spec && t.name == n));
                    moved.extend(bind_prop(conn, &p, "propagate")?);
                    continue;
                }
            },
            Row::Failed(ds) => ds,
            Row::Blocked(r, ds) => {
                let reason = format!(
                    "its spec's requires row `{r}` no longer checks: {}",
                    todo_reason(conn, Kind::Spec, &r, &ds)?
                );
                add_todo(conn, todo, Kind::Spec, &at, &reason)?;
                continue;
            }
        };
        let reason = todo_reason(conn, Kind::Spec, &n, &failed)?;
        add_todo(conn, todo, Kind::Spec, &at, &reason)?;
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
    let mut stack: Vec<MemberRef> = all_batch_refs(p);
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
    ops: &[(String, String)],
) -> Result<TopLevel, Diagnostic> {
    match kind {
        Kind::Effect => map_top(form, &mut effect_renamer(old, new, ops, binding))
            .map_err(|mut ds| ds.remove(0)),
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
    ops: &[(String, String)],
) -> Result<Form, Diagnostic> {
    if kind == Kind::Effect {
        return map_form(form, &mut effect_renamer(old, new, ops, binding))
            .map_err(|mut ds| ds.remove(0));
    }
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
    (old, new): (&str, &str),
    ops: &[(String, String)],
) -> Res<()> {
    rewrite_lock_source(conn, kind, row, |form| {
        renamed_prop(form, renamed, old, new, row, ops).map_err(one)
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

/// `store.name_exists` for each operation of `f` (if it is an effect) that a law is named: they
/// share the term namespace with definitions, and so with laws (H4).
fn op_law_clashes(conn: &Connection, f: &TopLevel) -> DbResult<Vec<Diagnostic>> {
    let mut out = Vec::new();
    if let TopLevel::Effect(e) = f {
        for o in &e.ops {
            if get_name(conn, Kind::Law, &o.name)?.is_some() {
                out.push(
                    Diagnostic::new(
                        "store.name_exists",
                        format!("a law named `{}` exists", o.name),
                    )
                    .at_path(&AstPath::root(f.name()))
                    .hint("choose another name for the operation"),
                );
            }
        }
    }
    Ok(out)
}

/// The moves of the operations of the effect `old` when it is renamed to `new`: each operation's
/// full name in `old`'s namespace and in `new`'s. Fails with `store.name_exists` when one would
/// land on a definition, a law or another effect's operation.
fn effect_op_moves(conn: &Connection, old: &str, new: &str) -> Res<Vec<(String, String)>> {
    let TopLevel::Effect(e) = stored_form(conn, Kind::Effect, old).map_err(one)? else {
        return Err(one(internal(format!("`{old}` is not an effect"))));
    };
    let (from, to) = (namespace_of(old), namespace_of(new));
    if from == to {
        // Its operations stay where they are.
        return Ok(Vec::new());
    }
    let moves: Vec<(String, String)> = e
        .ops
        .iter()
        .map(|o| {
            let short = crate::convert::relative(from, &o.name);
            (o.name.clone(), alang_syntax::qualify(to, &short))
        })
        .collect();
    let env = load_view(conn, &[]).map_err(one)?.env;
    for (_, n) in &moves {
        let taken = env.globals.contains_key(n)
            || env.ops.contains_key(n)
            || get_name(conn, Kind::Law, n).map_err(one)?.is_some();
        if taken {
            return Err(one(Diagnostic::new(
                "store.name_exists",
                format!("`{old}`'s operation would become `{n}`, which is already defined"),
            )
            .at_path(&AstPath::root(new))
            .hint(
                "an effect's operations move with it; rename or move that name first",
            )));
        }
        reserved(n, "operation").map_err(|d| one(d.at_path(&AstPath::root(old))))?;
    }
    Ok(moves)
}

/// Replaces `owner`'s rows `old` (of `kind`) with the rows `prepare` checks, `kept` naming
/// them: what `update` does to a spec's rows, a law, an effect's law rows and a handler's
/// conformance rows. A locked row may be neither dropped (checked first: it needs no
/// type-checking) nor changed, unless `drift`: then a locked row changes or goes like any other
/// and its lock drifts, as a library operation drifts every locked row over the library. Each
/// new row is stored and bound; an old row not in `kept` is unbound, with its todo entry (a kept
/// row `prepare` leaves out stays bound, for `sync_conformances` to put in todo).
fn replace_rows(
    tx: &Connection,
    kind: Kind,
    owner: &str,
    old: &[(String, MemberRef)],
    kept: &[String],
    drift: bool,
    prepare: impl FnOnce() -> Res<Vec<PreparedProp>>,
) -> Res<(Vec<PreparedProp>, Vec<Moved>)> {
    if !drift {
        refuse_locked_drops(tx, kind, owner, old, kept).map_err(one)?;
    }
    let prepared = prepare()?;
    let new_rows: Vec<(String, MemberRef, String)> = prepared
        .iter()
        .map(|p| (p.name.clone(), p.member(), p.source.clone()))
        .collect();
    if !drift {
        refuse_locked_changes(tx, kind, owner, old, &new_rows).map_err(one)?;
    }
    let mut moved = Vec::new();
    for p in &prepared {
        store_prop(tx, p).map_err(one)?;
        moved.extend(bind_prop(tx, p, "update").map_err(one)?);
    }
    for (n, _) in old {
        if !kept.contains(n) {
            set_name(tx, kind, n, None, "update").map_err(one)?;
            clear_todo(tx, kind, n).map_err(one)?;
        }
    }
    Ok((prepared, moved))
}

/// Replaces the law rows of `effect` (just updated, its dependents re-checked) with `laws`.
fn replace_law_rows(tx: &Connection, effect: &str, laws: &[EffectLawDecl]) -> Res<Vec<Moved>> {
    let old: Vec<(String, MemberRef)> = laws_of(tx, effect)
        .map_err(one)?
        .into_iter()
        .map(|(n, m, _)| (n, m))
        .collect();
    let kept: Vec<String> = laws
        .iter()
        .map(|d| prop_name(&d.effect, &d.law.name))
        .collect();
    let (_, moved) = replace_rows(tx, Kind::Law, effect, &old, &kept, false, || {
        let view = load_view(tx, &[]).map_err(one)?;
        let mut out = Vec::new();
        let mut errs = Vec::new();
        for d in laws {
            match prepare_props(tx, &view, &Form::EffectLaw(d.clone()), false) {
                Ok(ps) => out.extend(ps),
                Err(ds) => errs.extend(ds),
            }
        }
        if errs.is_empty() { Ok(out) } else { Err(errs) }
    })?;
    Ok(moved)
}

/// Replaces handler `c.handler`'s conformance rows for `c.effect` (only `H/L` when `c` names law
/// L) with the rows `c` elaborates to: rows for new laws are added, as `define` would.
fn update_conforms(tx: &Connection, c: &ConformsDecl) -> Res<Vec<Moved>> {
    let (h, e) = (&c.handler, &c.effect);
    let old: Vec<(String, MemberRef)> = conformances_of(tx, h)
        .map_err(one)?
        .into_iter()
        .filter(|(_, _, o)| &o.effect == e && (c.law.is_none() || o.law == c.law))
        .map(|(n, m, _)| (n, m))
        .collect();
    if old.is_empty() {
        return Err(one(Diagnostic::new(
            "store.not_found",
            format!("`{h}` has no conformance to `{e}` to update"),
        )
        .at_path(&AstPath::root(h.as_str()))
        .hint("use define to add it")));
    }
    let kept: Vec<String> = conformed_laws(tx, c)?
        .iter()
        .map(|d| prop_name(h, &d.law.name))
        .collect();
    let mut clashes = Vec::new();
    for row in kept.iter().filter(|r| !old.iter().any(|(n, _)| n == *r)) {
        clashes.extend(conformance_clash(tx, c, row, &[]).map_err(one)?);
    }
    if !clashes.is_empty() {
        return Err(clashes);
    }
    let (_, moved) = replace_rows(tx, Kind::Law, h, &old, &kept, false, || {
        let view = load_view(tx, &[]).map_err(one)?;
        prepare_props(tx, &view, &Form::Conforms(c.clone()), false)
    })?;
    Ok(moved)
}

/// Keeps every conformance to `effect` in step with its current laws (just replaced or added):
/// each handler with a conformance row for `effect`, or a
/// row pending its conformance to `effect` (`pending_conformances`), gets a row per law,
/// rebound when it changed, and loses the rows of dropped laws (AM3: all of them when no law is
/// left). A new row that another conformance or law already has fails the change
/// (`conforms.law_clash`, `store.name_exists`), and locked rows are refused as `update` refuses
/// them, or with `drift` (a library operation, whose laws the user can't change) drift. A row
/// that doesn't prepare goes to todo with its diagnostic, even a new law's row that was never
/// bound (then pending): it never fails the effect's change. `lenient` is import's (`define`).
pub(crate) fn sync_conformances(
    tx: &Connection,
    effect: &str,
    lenient: bool,
    drift: bool,
    todo: &mut Vec<TodoItem>,
) -> Res<Vec<Moved>> {
    let rows: Vec<(String, MemberRef, ConformsDecl)> = conformance_rows(tx)
        .map_err(one)?
        .into_iter()
        .filter(|(_, _, c)| c.effect == effect)
        .collect();
    let laws = laws_of(tx, effect).map_err(one)?;
    // Only this effect's pending rows: another effect's stay as they are.
    let pending: Vec<String> = pending_conformances(tx)
        .map_err(one)?
        .into_iter()
        .filter(|(_, e)| e == effect)
        .map(|(n, _)| n)
        .collect();
    let mut handlers: Vec<&str> = rows.iter().map(|(_, _, c)| c.handler.as_str()).collect();
    for n in &pending {
        if get_name(tx, Kind::Term, spec_target(n))
            .map_err(one)?
            .is_some()
        {
            handlers.push(spec_target(n));
        }
    }
    handlers.sort_unstable();
    handlers.dedup();
    if handlers.is_empty() {
        return Ok(Vec::new());
    }
    let view = load_view(tx, &[]).map_err(one)?;
    let mut moved = Vec::new();
    for h in handlers {
        let old: Vec<(String, MemberRef)> = rows
            .iter()
            .filter(|(_, _, c)| c.handler == h)
            .map(|(n, m, _)| (n.clone(), *m))
            .collect();
        let conforms = |law: &str| ConformsDecl {
            handler: h.to_string(),
            effect: effect.to_string(),
            law: Some(law.to_string()),
        };
        let kept: Vec<String> = laws
            .iter()
            .map(|(_, _, d)| prop_name(h, &d.law.name))
            .collect();
        // Never take another row's name (it would be rebound silently).
        let mut clashes = Vec::new();
        for (_, _, d) in &laws {
            let row = prop_name(h, &d.law.name);
            if !old.iter().any(|(n, _)| *n == row) {
                clashes
                    .extend(conformance_clash(tx, &conforms(&d.law.name), &row, &[]).map_err(one)?);
            }
        }
        if !clashes.is_empty() {
            return Err(clashes);
        }
        let mut failed = Vec::new();
        let (prepared, m) = replace_rows(tx, Kind::Law, h, &old, &kept, drift, || {
            let mut out = Vec::new();
            for (_, _, d) in &laws {
                let c = Form::Conforms(conforms(&d.law.name));
                match prepare_props(tx, &view, &c, lenient) {
                    Ok(ps) => out.extend(ps),
                    Err(ds) => failed.push((d.law.name.clone(), ds)),
                }
            }
            Ok(out)
        })?;
        moved.extend(m);
        todo.retain(|t| !(t.kind == Kind::Law && prepared.iter().any(|p| p.name == t.name)));
        // Kept despite the effect rule only on a lenient import, as `define` keeps it.
        for p in &prepared {
            if let Some(d) = &p.effectful {
                let reason = format!("{}: {}", d.code, d.message);
                add_todo(
                    tx,
                    todo,
                    Kind::Law,
                    &[(p.name.clone(), p.member())],
                    &reason,
                )
                .map_err(one)?;
            }
        }
        for (law, ds) in failed {
            let row = prop_name(h, &law);
            let reason = todo_reason(tx, Kind::Law, &row, &ds).map_err(one)?;
            if get_name(tx, Kind::Law, &row).map_err(one)?.is_none() {
                set_pending_todo(tx, todo, h, effect, &law, &reason)?;
            } else {
                set_todo(tx, Kind::Law, &row, &reason).map_err(one)?;
                todo.retain(|t| !(t.kind == Kind::Law && t.name == row));
                todo.push(TodoItem {
                    kind: Kind::Law,
                    name: row,
                    reason,
                    holes: Vec::new(),
                    fix: None,
                });
            }
        }
        // A row of `h` pending a law of this effect that is gone.
        for n in &pending {
            if spec_target(n) == h && !kept.contains(n) {
                clear_pending_todo(tx, todo, n)?;
            }
        }
    }
    Ok(moved)
}

/// Forgets the law rows an effect update left unbound: propagation rebinds a dropped law's row
/// (`E/L`, or a conformance's `H/L`) before the update's sync unbinds it, so neither its move nor
/// its todo entry stands. A pending conformance row is unbound by design and keeps its entry.
pub(crate) fn drop_unbound_laws(
    tx: &Connection,
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
) -> Res<()> {
    let pending: HashSet<String> = pending_conformances(tx)
        .map_err(one)?
        .into_iter()
        .map(|(n, _)| n)
        .collect();
    let mut unbound: HashSet<String> = HashSet::new();
    let names = moved
        .iter()
        .map(|m| (m.kind, &m.name))
        .chain(todo.iter().map(|t| (t.kind, &t.name)));
    for (kind, n) in names {
        if kind == Kind::Law
            && !pending.contains(n)
            && get_name(tx, Kind::Law, n).map_err(one)?.is_none()
        {
            unbound.insert(n.clone());
        }
    }
    moved.retain(|m| !(m.kind == Kind::Law && unbound.contains(&m.name)));
    todo.retain(|t| !(t.kind == Kind::Law && unbound.contains(&t.name)));
    Ok(())
}

/// Records the row `handler/law`, never bound, as pending its conformance to `effect`: a todo
/// entry (`reason`, and how it gets a row) and a `pending_conforms` row.
fn set_pending_todo(
    tx: &Connection,
    todo: &mut Vec<TodoItem>,
    handler: &str,
    effect: &str,
    law: &str,
    reason: &str,
) -> Res<()> {
    let row = prop_name(handler, law);
    let reason = format!(
        "{reason}; `{row}` has no row yet: it is added when `{handler}` meets `{effect}`'s law \
         `{law}` (update `{handler}` or `{effect}`, or define (conforms {handler} {effect} {law}))"
    );
    set_todo(tx, Kind::Law, &row, &reason).map_err(one)?;
    set_pending(tx, &row, effect).map_err(one)?;
    todo.retain(|t| !(t.kind == Kind::Law && t.name == row));
    todo.push(TodoItem {
        kind: Kind::Law,
        name: row,
        reason,
        holes: Vec::new(),
        fix: None,
    });
    Ok(())
}

/// Forgets the pending row `row`: its todo entry and its `pending_conforms` row.
fn clear_pending_todo(tx: &Connection, todo: &mut Vec<TodoItem>, row: &str) -> Res<()> {
    clear_todo(tx, Kind::Law, row).map_err(one)?;
    clear_pending(tx, row).map_err(one)?;
    todo.retain(|t| !(t.kind == Kind::Law && t.name == row));
    Ok(())
}

/// Retries the pending conformance rows of `handlers` (terms whose members just moved): each
/// is prepared against the effect it is pending for, and bound when it now prepares and its
/// name is free; otherwise its todo reason is refreshed. It never fails the update. Rows pending
/// for `synced` (an effect being updated) are left to its sync, which follows: retried here,
/// a row of a law the update drops would be bound against the old law, then unbound.
fn retry_pending_conformances(
    tx: &Connection,
    handlers: &HashSet<&str>,
    synced: Option<&str>,
    moved: &mut Vec<Moved>,
    todo: &mut Vec<TodoItem>,
) -> Res<()> {
    let pending: Vec<(String, String)> = pending_conformances(tx)
        .map_err(one)?
        .into_iter()
        .filter(|(n, e)| handlers.contains(spec_target(n)) && synced != Some(e.as_str()))
        .collect();
    if pending.is_empty() {
        return Ok(());
    }
    let view = load_view(tx, &[]).map_err(one)?;
    for (row, effect) in pending {
        let (handler, law) = (spec_target(&row), prop_part(&row));
        let c = ConformsDecl {
            handler: handler.to_string(),
            effect: effect.clone(),
            law: Some(law.to_string()),
        };
        let clash = conformance_clash(tx, &c, &row, &[]).map_err(one)?;
        let prepared = match clash {
            Some(d) => Err(vec![d]),
            None => prepare_props(tx, &view, &Form::Conforms(c), false),
        };
        match prepared {
            Ok(ps) => {
                for p in &ps {
                    store_prop(tx, p).map_err(one)?;
                    todo.retain(|t| !(t.kind == Kind::Law && t.name == p.name));
                    moved.extend(bind_prop(tx, p, "propagate").map_err(one)?);
                }
            }
            Err(ds) => {
                let reason = todo_reason(tx, Kind::Law, &row, &ds).map_err(one)?;
                set_pending_todo(tx, todo, handler, &effect, law, &reason)?;
            }
        }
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
            lib_watch: None,
        })
    }

    /// Opens an image of format 5 (`REWRITE_BELOW`) up to the current one read-only, without
    /// setting it up: for `alang migrate`, which exports it. Writing through the result fails. A
    /// newer format is `store.newer_image`; a format below 5 (before S1) is
    /// `store.needs_rewrite`, so no group in a format older than 5 reaches it.
    pub fn open_legacy(path: impl AsRef<Path>) -> Result<Codebase, Diagnostic> {
        let conn = Connection::open_with_flags(
            path,
            rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY | rusqlite::OpenFlags::SQLITE_OPEN_NO_MUTEX,
        )
        .map_err(internal)?;
        Self::wait_when_busy(&conn)?;
        refuse_newer(&conn)?;
        refuse_rewrite(&conn)?;
        Ok(Codebase {
            conn,
            lenient: false,
            lib_watch: None,
        })
    }

    /// `store.prelude_conflict` when the image's current names clash with anything built in
    /// since it may have been written (B1's, N4's, N6's and N7a's built-in terms and types, and
    /// the prelude types NetError and TlsError and their constructors), by types, constructors,
    /// terms, effects, operations or laws: `alang migrate` refuses such an image up front. Names
    /// under a library's mount are exempt: migrate keeps them (`install_trusted`). Reads only,
    /// so it works on an `open_legacy` codebase.
    pub fn refuse_late_builtins(&self) -> Result<(), Diagnostic> {
        crate::prelude::refuse_late_builtins(&self.conn)
    }

    /// `parse.reserved_word` when an image has current sources, libraries' included, that use a
    /// word reserved since its format as a name: `do`, `cond`, `else` or `->>` below Y1's format
    /// (`KEYWORDS_SINCE`), `letrec` below LR1's (`LETREC_SINCE`), or any symbol starting with
    /// `?` (now a typed hole) below TH1's (`HOLES_SINCE`). `alang migrate` refuses it up front,
    /// with every use listed. Reads only.
    pub fn refuse_late_keywords(&self) -> Result<(), Diagnostic> {
        crate::keywords::refuse_late_keywords(&self.conn)
    }

    /// Every current name outside a library's mount that clashes with anything built in since
    /// images may have been written (B1's, N4's, N6's and N7a's built-ins, and N4's and N6's
    /// prelude names), described (``term `geo.round` (ends in `round`)``): what
    /// `refuse_late_builtins` refuses.
    pub fn late_builtin_clashes(&self) -> Result<Vec<String>, Diagnostic> {
        crate::prelude::late_builtin_clashes(&self.conn)
    }

    pub fn open_in_memory() -> Result<Codebase, Diagnostic> {
        let conn = Connection::open_in_memory().map_err(internal)?;
        Self::wait_when_busy(&conn)?;
        init(&conn)?;
        crate::prelude::ensure(&conn)?;
        Ok(Codebase {
            conn,
            lenient: false,
            lib_watch: None,
        })
    }

    /// Import mode (plan A12): properties refused by the effect rule are still stored, with a
    /// todo entry, so an old image always imports. Only `import` and `migrate` use it.
    pub fn set_lenient_import(&mut self, on: bool) {
        self.lenient = on;
    }

    /// Adds new names: data types, effects and definitions that may refer to each other and to
    /// anything already named, and specs and laws about them. Code is added first, so properties
    /// may use definitions from the same batch. The source may start with `(namespace …)` and
    /// `(use …)`.
    pub fn define(&mut self, source: &str) -> Res<Defined> {
        let mut out = self
            .define_batches(&[source])
            .map_err(|ds| crate::fix::with_edit_fixes(source, ds))?;
        self.attach_hole_infos(&mut out.todo);
        self.attach_fixes(&mut out.todo);
        Ok(out)
    }

    /// `define` for several sources at once, each with its own directives (an imported tree has
    /// one per file). Each can use the names any of them define.
    pub fn define_batches(&mut self, sources: &[&str]) -> Res<Defined> {
        let forms = self.resolve_writable(sources)?;
        let mut out = self.define_forms(forms)?;
        let terms = out.items.iter().filter(|i| i.kind == Kind::Term);
        out.warnings
            .extend(self.main_warnings(terms.map(|i| i.name.as_str())));
        Ok(out)
    }

    /// `effect.main_unhandled` for each of the term names `terms` named `main` (last segment)
    /// whose result spine performs a user effect: what `build` refuses as
    /// `type.unhandled_effect`, and `eval` of a call to it too (H8). Exactly std's Fs is
    /// handled there (`EvalContext::edge_handler`), so it is not warned about. Runs after the
    /// define or update committed; any error here is ignored, since a warning must never fail
    /// either.
    fn main_warnings<'a>(&self, terms: impl IntoIterator<Item = &'a str>) -> Vec<Diagnostic> {
        let mut mains: Vec<&str> = terms
            .into_iter()
            .filter(|n| last_segment(n) == "main")
            .collect();
        mains.sort_unstable();
        mains.dedup();
        if mains.is_empty() {
            return Vec::new();
        }
        let Ok(cx) = self.eval_context() else {
            return Vec::new();
        };
        let mut warnings = Vec::new();
        for name in mains {
            let Ok(m) = alang_types::check_expr(cx.env(), &Expr::Var(name.to_string())) else {
                continue;
            };
            let user = alang_types::user_spine_labels(&m.scheme);
            // Build and eval run a main leaving only std's Fs under with-real-fs (V8 Q1 = A).
            if !user.is_empty() && cx.edge_handler(&user).is_none() {
                warnings.push(
                    Diagnostic::new(
                        "effect.main_unhandled",
                        format!(
                            "`{}` performs {}, which no handler handles, so build and eval of it \
                             will refuse it",
                            name,
                            user.join(", ")
                        ),
                    )
                    .at_path(&AstPath::root(name))
                    .hint(cx.edge_refusal_hint(
                        &user,
                        "wrap main's body in (handle …), with a clause for each operation",
                    )),
                );
            }
        }
        warnings
    }

    /// `define_batches` for `import` and `migrate`, which may hold two effects with one hash and
    /// a user of both: see `define_or_split`.
    pub fn import_batches(&mut self, sources: &[&str]) -> Res<Defined> {
        let forms = self.resolve_writable(sources)?;
        self.atomically(|cb| cb.define_or_split(forms))
    }

    /// The forms of `sources`, resolved together, refusing names under a mounted library. Not in
    /// `define_forms`: install defines under a mount it hasn't recorded yet.
    fn resolve_writable(&self, sources: &[&str]) -> Res<Vec<Form>> {
        let forms = resolve_sources(&self.conn, sources)?;
        let libs = all_libs(&self.conn).map_err(one)?;
        for f in &forms {
            refuse_read_only_in(&libs, f.name()).map_err(one)?;
        }
        Ok(forms)
    }

    /// `define_forms` as one batch. Only if that is `store.duplicate_effect` (a user of two
    /// effects with one hash, H25) is the attempt undone and the forms defined in two batches:
    /// first the effects and every data type or effect they reach, then the rest, which then see
    /// the two effects as one. The caller's savepoint must cover it.
    ///
    /// Known limits of the split: a form of the first batch that mentions two such effects is
    /// still `store.duplicate_effect`; and the rest cannot use the constructors of a data type
    /// of the first batch whose structural twin is already stored under a smaller name
    /// (`resolve.unknown_ctor`), because data twins do not alias their constructors.
    pub(crate) fn define_or_split(&mut self, forms: Vec<Form>) -> Res<Defined> {
        let duplicate = |d: &Diagnostic| d.code == "store.duplicate_effect";
        let why: Vec<Diagnostic> = match self.atomically(|cb| cb.define_forms(forms.clone())) {
            Err(ds) if ds.iter().any(duplicate) => ds.into_iter().filter(duplicate).collect(),
            r => return r,
        };
        // If the split fails too, say why the import was split: its errors may not mention the
        // twin effects at all.
        let explain = |mut ds: Vec<Diagnostic>| {
            if !ds.iter().any(duplicate) {
                ds.extend(why.iter().map(|d| {
                    let mut d = d.clone();
                    d.message = format!(
                        "this import was defined in two batches, effects first, because {}",
                        d.message
                    );
                    d.hint = Some(
                        "the errors before this one come from the split; using one name for both \
                         effects lets the import be defined as one batch"
                            .into(),
                    );
                    d
                }));
            }
            ds
        };
        // Keyed by bare name across data types and effects: safe, because resolve refuses a
        // data type and an effect with the same name (`resolve.duplicate_type`).
        let types: HashMap<&str, &Form> = forms
            .iter()
            .filter(|f| matches!(f, Form::Top(TopLevel::Data(_) | TopLevel::Effect(_))))
            .map(|f| (f.name(), f))
            .collect();
        let mut first: HashSet<&str> = HashSet::new();
        let mut work: Vec<&str> = forms
            .iter()
            .filter(|f| matches!(f, Form::Top(TopLevel::Effect(_))))
            .map(|f| f.name())
            .collect();
        while let Some(n) = work.pop() {
            let Some((&key, &form)) = types.get_key_value(n) else {
                continue;
            };
            if !first.insert(key) {
                continue;
            }
            let _ = map_form(form, &mut |site, n, _| {
                if site == Site::Type
                    && let Some((&k, _)) = types.get_key_value(n)
                {
                    work.push(k);
                }
                Ok(n.to_string())
            });
        }
        let first: HashSet<String> = first.into_iter().map(str::to_string).collect();
        let (early, rest): (Vec<Form>, Vec<Form>) = forms.into_iter().partition(|f| {
            matches!(f, Form::Top(TopLevel::Data(_) | TopLevel::Effect(_)))
                && first.contains(f.name())
        });
        let mut out = self.define_forms(early).map_err(explain)?;
        if !rest.is_empty() {
            let more = self.define_forms(rest).map_err(explain)?;
            out.items.extend(more.items);
            out.refines.extend(more.refines);
            out.effects_inferred.extend(more.effects_inferred);
            out.todo.extend(more.todo);
            // Always empty: define_forms never sets warnings (only define_batches adds them);
            // kept for symmetry with the other fields.
            out.warnings.extend(more.warnings);
        }
        Ok(out)
    }

    /// `define` for forms whose binders and references are already full names: no directives,
    /// no resolution.
    pub(crate) fn define_forms(&mut self, forms: Vec<Form>) -> Res<Defined> {
        let mut code = Vec::new();
        let mut props = Vec::new();
        let mut assumes = Vec::new();
        // `resolve_sources` has split them; a library's batch comes here unsplit.
        for f in split_effect_laws(forms) {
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
                    .hint("use update to replace it (on the command line: alang update NAME FILE)"),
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
            errs.extend(op_law_clashes(&self.conn, f).map_err(one)?);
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
        // The annotations as written, to compare with the stored types once checked.
        let anns = annotations(&code);
        let tx = self.conn.savepoint().map_err(|e| one(internal(e)))?;
        let mut items = Vec::new();
        let mut refines = Vec::new();
        if !code.is_empty() || (props.is_empty() && assumes.is_empty()) {
            // The batch's assumptions apply to its own code (plan A11).
            let assumed: Vec<String> = assumes.iter().map(|a| a.name.clone()).collect();
            let p = prepare_assuming(&tx, code, &assumed)?;
            store(&tx, &p).map_err(one)?;
            bind_watched(&tx, &p, "define", self.lib_watch.as_ref()).map_err(one)?;
            items = p.items();
        }
        let effects_inferred = effects_inferred(anns, &items);
        // After the code they are about, before the properties that may rely on them. A todo
        // the re-check makes stays stored, as in `update`.
        let (mut moved, mut todo) = (Vec::new(), Vec::new());
        let mut assumed_terms = Vec::new();
        for a in &assumes {
            let (m, term) = crate::assume::store_assumption(&tx, &a.name).map_err(one)?;
            assumed_terms.push(term);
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
        // Once all of them are stored (see `store_assumption`). The re-check may move a term
        // of the batch that another of its assumptions reaches (a stored `use` calling an
        // assumed `down` loses its div): such a claim is stored again for the new member, and
        // the moved terms' dependents re-checked, until nothing of the batch moves.
        let mut seeds = assumed_terms.clone();
        let mut rounds = 0;
        // The batch's names in todo that reach an old version of an assumed term are re-checked
        // each round too (see `recheck_stuck`): moving one of the batch's own terms is then
        // caught below like a move of `recheck_dependents`.
        let assumed_names: Vec<String> = assumes.iter().map(|a| a.name.clone()).collect();
        while !seeds.is_empty() {
            recheck_dependents(&tx, &seeds, &mut moved, &mut todo).map_err(one)?;
            crate::assume::recheck_stuck(&tx, &assumed_names, &mut moved, &mut todo)
                .map_err(one)?;
            seeds.clear();
            for (i, a) in assumes.iter().enumerate() {
                let now = get_name(&tx, Kind::Term, &a.name).map_err(one)?;
                if now.is_some() && now != Some(assumed_terms[i]) {
                    let (m, term) = crate::assume::store_assumption(&tx, &a.name).map_err(one)?;
                    assumed_terms[i] = term;
                    seeds.push(term);
                    todo.retain(|t| !(t.kind == Kind::Assumption && t.name == a.name));
                    if let Some(it) = items
                        .iter_mut()
                        .find(|it| it.kind == Kind::Assumption && it.name == a.name)
                    {
                        it.hash = m.hash;
                        it.idx = m.idx;
                    }
                }
            }
            rounds += 1;
            if rounds > assumes.len() + 1 {
                return Err(one(internal(
                    "the batch's assumptions kept moving their terms",
                )));
            }
        }
        // Effect laws are bound first: a `conforms` of the batch reads its effect's laws from
        // their rows.
        let (laws, props): (Vec<Form>, Vec<Form>) = props
            .into_iter()
            .partition(|f| matches!(f, Form::EffectLaw(_)));
        let mut prop_todo = Vec::new();
        // The effects a standalone `(effect-law E L B)` adds a law to: their conformances follow.
        let mut extended: Vec<String> = laws
            .iter()
            .filter_map(|f| match f {
                Form::EffectLaw(d) => Some(d.effect.clone()),
                _ => None,
            })
            .collect();
        extended.sort();
        extended.dedup();
        for (phase, props) in [laws, props].into_iter().enumerate() {
            if phase == 1 {
                for e in &extended {
                    // A library's install or upgrade (it holds `lib_watch`) drifts locked rows.
                    let drift = self.lib_watch.is_some();
                    sync_conformances(&tx, e, self.lenient, drift, &mut prop_todo)?;
                }
            }
            if props.is_empty() {
                continue;
            }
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
            refines.extend(prepared.iter().filter_map(PreparedProp::refinement));
            for p in &prepared {
                store_prop(&tx, p).map_err(one)?;
                bind_prop(&tx, p, "define").map_err(one)?;
                if let Some(d) = &p.effectful {
                    add_todo(
                        &tx,
                        &mut prop_todo,
                        p.kind,
                        &[(p.name.clone(), p.member())],
                        &format!("{}: {}", d.code, d.message),
                    )
                    .map_err(one)?;
                }
                items.push(p.item());
            }
        }
        // The bound names waiting for a fill (TH1), whatever moved them.
        let mut bound: Vec<(Kind, String)> = items
            .iter()
            .map(|i| (i.kind, i.name.clone()))
            .chain(moved.iter().map(|m| (m.kind, m.name.clone())))
            .collect();
        bound.sort();
        bound.dedup();
        let todo = crate::holes::todo_items(&tx, &bound).map_err(one)?;
        tx.commit().map_err(|e| one(internal(e)))?;
        Ok(Defined {
            items,
            refines,
            effects_inferred,
            warnings: Vec::new(),
            todo,
        })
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
        self.update_unfixed(name, source)
            .map_err(|ds| crate::fix::with_update_edit_fixes(name, source, ds))
    }

    /// `update`, with the checker's repairs left on its diagnostics and no `fix` (W1b): for
    /// callers that place the source themselves (`patch`, `fill`).
    pub(crate) fn update_unfixed(&mut self, name: &str, source: &str) -> Res<Updated> {
        let mut out = self.update_capped(name, source, None)?;
        self.attach_hole_infos(&mut out.todo);
        self.attach_fixes(&mut out.todo);
        self.attach_type_changes(&mut out.moved);
        Ok(out)
    }

    /// Sets `old_type`/`new_type` on each moved term whose own type text changed (A1 R3.2). The
    /// update has committed: a type that can't be computed leaves both `None`.
    fn attach_type_changes(&self, moved: &mut [Moved]) {
        if !moved
            .iter()
            .any(|m| m.kind == Kind::Term && m.old.is_some())
        {
            return;
        }
        let Ok(view) = load_view(&self.conn, &[]) else {
            return;
        };
        for m in moved.iter_mut() {
            let (Kind::Term, Some(o)) = (m.kind, m.old) else {
                continue;
            };
            if let (Ok(old), Ok(new)) = (
                self.member_type_text(&view, o),
                self.member_type_text(&view, m.new),
            ) && old != new
            {
                m.old_type = Some(old);
                m.new_type = Some(new);
            }
        }
    }

    /// The type text of the term member `m`, from its stored group, as `view` shows a spec's.
    fn member_type_text(&self, view: &View, m: MemberRef) -> Result<String, Diagnostic> {
        let defs = load_term_group(&self.conn, m.hash)?;
        let d = defs
            .get(m.idx as usize)
            .ok_or_else(|| internal("member index out of range"))?;
        Ok(type_text(
            &def_scheme(d, m.hash, view.ty_names())?.to_surface(),
        ))
    }

    /// The hole reports of the current terms `names` that hold holes, as `todo` gives them (TH1),
    /// by name; a name without holes, or whose reports can't be computed, is left out.
    pub(crate) fn hole_infos(
        &self,
        names: &[String],
    ) -> HashMap<String, Vec<crate::holes::HoleInfo>> {
        if names.is_empty() {
            return HashMap::new();
        }
        match load_view(&self.conn, &[]) {
            Ok(view) => crate::holes::todo_infos(&self.conn, &Scope::from_env(&view.env), names),
            // The mutation these reports go with has already committed: failing now would
            // report an error for a change that was made. The todo entries still say which
            // terms hold holes, just without their reports.
            Err(_) => HashMap::new(),
        }
    }

    /// Gives each term's own `type.hole` entry in a mutation's `todo` its holes' reports. Runs
    /// after the mutation committed, so it never fails it.
    fn attach_hole_infos(&self, todo: &mut [TodoItem]) {
        let holed: Vec<String> = todo
            .iter()
            .filter(|t| t.kind == Kind::Term && crate::holes::is_own_hole_reason(&t.reason))
            .map(|t| t.name.clone())
            .collect();
        let mut infos = self.hole_infos(&holed);
        for t in todo.iter_mut().filter(|t| t.kind == Kind::Term) {
            if let Some(h) = infos.remove(&t.name) {
                t.holes = h;
            }
        }
    }

    /// Replaces hole `hole` of the term `name` with the expression `source` and re-checks it,
    /// as `update` does, with the same reply (TH1). `hole` is a number as `view` and `todo` show
    /// it (`2`, `?2`) or a hole's name (`acc`, `?acc`); a named hole is replaced at every
    /// occurrence, whichever way it is given. `source` may hold holes itself.
    ///
    /// The fill is spliced into `view`'s source at the holes' spans, re-printed so that a
    /// comment or odd spacing in it can't change the text around it, and the result goes to
    /// `update`. A fill that fails changes nothing.
    pub fn fill(&mut self, name: &str, hole: &str, source: &str) -> Res<Updated> {
        let fill = alang_syntax::parse_expr(source)
            .map_err(one)?
            .to_sexpr()
            .to_string();
        if get_name(&self.conn, Kind::Term, name)
            .map_err(one)?
            .is_none()
        {
            // A data type or an effect has no holes; a name nothing has is not found.
            for kind in Kind::ALL {
                if get_name(&self.conn, kind, name).map_err(one)?.is_some() {
                    return Err(one(no_such_hole(name, hole)));
                }
            }
            return Err(one(not_found(&self.conn, name)));
        }
        refuse_read_only(&self.conn, name).map_err(one)?;
        let scope = Scope::from_env(&load_view(&self.conn, &[]).map_err(one)?.env);
        let text = display_form(&self.conn, &scope, Kind::Term, name).map_err(one)?;
        let TopLevel::Def(def) = stored_form(&self.conn, Kind::Term, name).map_err(one)? else {
            return Err(one(internal(format!(
                "`{name}`'s stored form is not a def"
            ))));
        };
        // Occurrences in pre-order, which is the text order of `text` (TH1 D1).
        let occurrences = alang_syntax::holes_in(&def.body);
        let named = |n: &str| -> Vec<usize> {
            (0..occurrences.len())
                .filter(|&k| occurrences[k].name.as_deref() == Some(n))
                .collect()
        };
        let key = hole.strip_prefix('?').unwrap_or(hole);
        let wanted: Vec<usize> = if !key.is_empty() && key.bytes().all(|b| b.is_ascii_digit()) {
            let n = key.parse::<u32>().ok();
            match occurrences.iter().position(|h| Some(h.index) == n) {
                Some(k) => match occurrences[k].name.as_deref() {
                    Some(name) => named(name),
                    None => vec![k],
                },
                None => Vec::new(),
            }
        } else {
            named(key)
        };
        if wanted.is_empty() {
            return Err(one(no_such_hole(name, hole)));
        }
        let spans = alang_syntax::hole_spans(&text)
            .map_err(|d| one(internal(format!("`{name}`'s source does not read: {d:?}"))))?;
        if spans.len() != occurrences.len() {
            return Err(one(internal(format!(
                "`{name}`'s source shows {} holes, its form has {}",
                spans.len(),
                occurrences.len()
            ))));
        }
        let mut new = text;
        for &k in wanted.iter().rev() {
            new.replace_range(spans[k].start..spans[k].end, &fill);
        }
        self.update_unfixed(name, &new)
            .map_err(crate::fix::without_repairs)
    }

    /// `update`, with at most `cap` group moves in propagation (`move_cap` when `None`).
    fn update_capped(&mut self, name: &str, source: &str, cap: Option<usize>) -> Res<Updated> {
        refuse_read_only(&self.conn, name).map_err(one)?;
        let form = resolve_update(&self.conn, name, source)?;
        if form.name() != name {
            return Err(one(update_mismatch(name, form.name())));
        }
        // An effect's laws replace its law rows once its operations are updated.
        let mut split = split_effect_laws(vec![form]).into_iter();
        let form = split
            .next()
            .ok_or_else(|| one(internal("an update with no form")))?;
        let laws: Vec<EffectLawDecl> = split
            .filter_map(|f| match f {
                Form::EffectLaw(d) => Some(d),
                _ => None,
            })
            .collect();
        let form = match form {
            Form::Top(t) => t,
            Form::AssumeTotal(a) => return self.reaffirm(&a.name),
            Form::EffectLaw(d) => {
                return Err(one(Diagnostic::new(
                    "store.not_found",
                    format!(
                        "`{}` has no law row to update on its own: an effect's laws are part of its form",
                        prop_name(&d.effect, &d.law.name)
                    ),
                )
                .at_path(&AstPath::root(name))
                .hint("update the effect form to change its laws: (effect NAME OP… (law L BODY)…)")));
            }
            other => return self.update_props(name, other),
        };
        let kind = kind_of(&form);
        let clashes = op_law_clashes(&self.conn, &form).map_err(one)?;
        if !clashes.is_empty() {
            return Err(clashes);
        }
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
            let p = if kind == Kind::Data {
                prepare_data_update(&tx, forms.clone())
            } else {
                prepare(&tx, forms.clone())
            }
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
        // The new form's annotation as written, against its stored type (as `define`).
        let effects_inferred = effects_inferred(annotations(&forms[..1]), &p.items());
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
        // Propagation re-validates the options of every data type that moved, this one too.
        propagate(&tx, &mut moved, &mut todo, cap, &frozen).map_err(one)?;
        // A handler that moved (updated, or through a dependency) may now meet a law its pending
        // conformance rows wait for.
        let mut terms: HashSet<&str> = moved
            .iter()
            .filter(|m| m.kind == Kind::Term)
            .map(|m| m.name.as_str())
            .collect();
        if kind == Kind::Term {
            terms.insert(name);
        }
        let mut retried = Vec::new();
        let synced = (kind == Kind::Effect).then_some(name);
        retry_pending_conformances(&tx, &terms, synced, &mut retried, &mut todo)?;
        moved.extend(retried);
        // Even when the operations (and so the hash) stay: each of the effect's rows is now
        // rebound or unbound, so propagation's todo entries for them are settled. Locked rows
        // are compared as propagation left them, so an operation change drifts a locked law
        // whose text stays, rather than refusing the update.
        if kind == Kind::Effect {
            moved.extend(replace_law_rows(&tx, name, &laws)?);
            todo.retain(|t| !(t.kind == Kind::Law && spec_target(&t.name) == name));
            moved.extend(sync_conformances(&tx, name, false, false, &mut todo)?);
            drop_unbound_laws(&tx, &mut moved, &mut todo)?;
        }
        // What moved and now waits for a fill (TH1): the updated form, if it has holes, and the
        // dependents that reach one.
        let waiting: Vec<(Kind, String)> = moved
            .iter()
            .map(|m| (m.kind, m.name.clone()))
            .chain(std::iter::once((kind, name.to_string())))
            .filter(|(k, n)| !todo.iter().any(|t| t.kind == *k && &t.name == n))
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect();
        todo.extend(crate::holes::todo_items(&tx, &waiting).map_err(one)?);
        tx.commit().map_err(|e| one(internal(e)))?;
        let moved = merge_moves(moved);
        let terms = moved.iter().filter(|m| m.kind == Kind::Term);
        let warnings = self.main_warnings(
            terms
                .map(|m| m.name.as_str())
                .chain((kind == Kind::Term).then_some(name)),
        );
        Ok(Updated {
            moved,
            todo,
            refines: Vec::new(),
            effects_inferred,
            warnings,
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
        if let Form::Conforms(c) = &form {
            let moved = update_conforms(&tx, c)?;
            tx.commit().map_err(|e| one(internal(e)))?;
            return Ok(Updated {
                moved,
                // It binds every row it prepares or fails whole: nothing goes to todo.
                todo: Vec::new(),
                refines: Vec::new(),
                effects_inferred: Vec::new(),
                warnings: Vec::new(),
            });
        }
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
            Form::Spec(s) => crate::props::row_names(s)
                .map(|p| format!("{}/{}", s.name, p))
                .collect(),
            _ => vec![name.to_string()],
        };
        let (prepared, moved) = replace_rows(&tx, kind, name, &old, &kept, false, || {
            let view = load_view(&tx, &[]).map_err(one)?;
            prepare_props(&tx, &view, &form, false)
        })?;
        // Rows that use a definition with holes wait for its fill (TH1).
        let rows: Vec<(Kind, String)> = prepared.iter().map(|p| (kind, p.name.clone())).collect();
        let todo = crate::holes::todo_items(&tx, &rows).map_err(one)?;
        tx.commit().map_err(|e| one(internal(e)))?;
        let refines = prepared
            .iter()
            .filter_map(crate::props::PreparedProp::refinement)
            .collect();
        Ok(Updated {
            moved,
            todo,
            refines,
            effects_inferred: Vec::new(),
            warnings: Vec::new(),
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
        // A definition's locked spec rows, or an effect's locked laws, keep it put (R2).
        if matches!(kind, Kind::Term | Kind::Effect) {
            refuse_locked_target_rename(&self.conn, old).map_err(one)?;
        }
        let valid = is_valid_symbol(new)
            && match kind {
                Kind::Term => is_var_name(new) && !Env::new().builtins.contains_key(new),
                Kind::Data | Kind::Effect => {
                    is_ctor_name(new)
                        && !BUILTIN_TYPES.iter().any(|(n, _)| *n == new)
                        && !alang_types::PRELUDE
                            .iter()
                            .chain(alang_types::PRELUDE_NET)
                            .chain(alang_types::PRELUDE_TLS)
                            .any(|(n, _)| *n == new)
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
                    Kind::Data | Kind::Effect => "type and effect names start with an uppercase letter and may not be built-in or prelude types",
                    Kind::Spec | Kind::Law | Kind::Assumption => "specs, laws and assumptions are renamed along with the definitions they mention",
                }),
            ));
        }
        // A namespaced name may not end in a built-in name (as `define` refuses).
        if let Some(what) = match kind {
            Kind::Term => Some("definition"),
            Kind::Data | Kind::Effect => Some("type"),
            Kind::Spec | Kind::Law | Kind::Assumption => None,
        } {
            reserved(new, what).map_err(|d| one(d.at_path(&AstPath::root(old))))?;
        }
        if let Some(d) = crate::via::refuse_rename(&self.conn, kind, old, new).map_err(one)? {
            return Err(one(d));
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
            let what = |k: Kind| match k {
                Kind::Term => "a definition",
                Kind::Data => "a data type",
                Kind::Effect => "an effect",
                Kind::Spec => "a spec property",
                Kind::Law => "a law",
                Kind::Assumption => "an assumption",
            };
            for other in [Kind::Term, Kind::Data, Kind::Effect] {
                if other != kind && get_name(&tx, other, old).map_err(one)?.is_some() {
                    d = d.hint(format!("`{old}` is {}, not {}", what(other), what(kind)));
                    break;
                }
            }
            return Err(one(d));
        };
        // Data types and effects share the type namespace (H4).
        let same_namespace: &[Kind] = if kind.is_type_level() {
            &[Kind::Data, Kind::Effect]
        } else {
            std::slice::from_ref(&kind)
        };
        for &k in same_namespace {
            if get_name(&tx, k, new).map_err(one)?.is_some() {
                return Err(one(Diagnostic::new(
                    "store.name_exists",
                    format!("`{new}` is already defined"),
                )
                .at_path(&AstPath::root(new))));
            }
        }
        // An effect's operations live in its namespace: moving it moves them (old full name,
        // new full name), and they must not land on a name that is taken.
        let ops = if kind == Kind::Effect {
            effect_op_moves(&tx, old, new)?
        } else {
            Vec::new()
        };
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
            // Its conformance rows move with it (V8).
            for (row, _, _) in conformances_of(&tx, old).map_err(one)? {
                let new_row = prop_name(new, prop_part(&row));
                for k in [Kind::Law, Kind::Spec] {
                    if get_name(&tx, k, &new_row).map_err(one)?.is_some() {
                        return Err(one(Diagnostic::new(
                            "store.name_exists",
                            format!("`{old}`'s conformance `{row}` would become `{new_row}`, which is already defined"),
                        )
                        .at_path(&AstPath::root(new))
                        .hint("rename or update that law or spec first")));
                    }
                }
            }
        }
        let own = stored_form(&tx, kind, old).map_err(one)?;
        let own = renamed_form(&own, kind, old, new, old, &ops).map_err(one)?;
        // A data type's canonical name may move to a twin (A1.5), changing what its via names
        // mean; a definition's new namespace may not see the opaque constructors it uses (A9).
        // A definition taking a name some type's option names, but that nothing binds, gives
        // that option a function.
        let watch = match kind {
            Kind::Data => Some(crate::via::Watch::before(&tx, [m], &[]).map_err(one)?),
            Kind::Term => Some(crate::via::Watch::before(&tx, [], &[new]).map_err(one)?),
            _ => None,
        };
        let mut moved_forms = vec![Form::Top(own.clone())];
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
                let form = renamed_prop(&form, kind, old, new, &row, &ops).map_err(one)?;
                moved_forms.push(form.clone());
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
                rename_lock_source(&tx, Kind::Spec, &new_row, kind, (old, new), &ops)?;
            }
            // So do its conformance rows `old/L` (none is locked: refused above).
            for (row, cm, c) in conformances_of(&tx, old).map_err(one)? {
                let form =
                    renamed_prop(&Form::Conforms(c), kind, old, new, &row, &ops).map_err(one)?;
                moved_forms.push(form.clone());
                let new_row = prop_name(new, prop_part(&row));
                set_name(&tx, Kind::Law, &row, None, &format!("rename to {new_row}"))
                    .map_err(one)?;
                set_name(
                    &tx,
                    Kind::Law,
                    &new_row,
                    Some((cm, &form.to_sexpr().to_string())),
                    &format!("rename from {row}"),
                )
                .map_err(one)?;
                rename_todo(&tx, Kind::Law, &row, &new_row).map_err(one)?;
                rename_lock(&tx, Kind::Law, &row, &new_row).map_err(one)?;
                rename_lock_source(&tx, Kind::Law, &new_row, kind, (old, new), &ops)?;
            }
            // And its pending ones, which have only a todo entry.
            for (row, _) in pending_conformances(&tx).map_err(one)? {
                if spec_target(&row) == old {
                    let to = prop_name(new, prop_part(&row));
                    rename_todo(&tx, Kind::Law, &row, &to).map_err(one)?;
                    rename_pending(&tx, &row, &to).map_err(one)?;
                }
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
                rename_lock_source(&tx, Kind::Assumption, new, kind, (old, new), &ops)?;
            }
        }
        // The renamed effect's law rows move with it, as a definition's spec does (none is
        // locked: refused above).
        if kind == Kind::Effect {
            // Rows pending a conformance to it follow it.
            rename_pending_effect(&tx, old, new).map_err(one)?;
            for (row, lm, d) in laws_of(&tx, old).map_err(one)? {
                let form =
                    renamed_prop(&Form::EffectLaw(d), kind, old, new, &row, &ops).map_err(one)?;
                let new_row = prop_name(new, prop_part(&row));
                if get_name(&tx, Kind::Law, &new_row).map_err(one)?.is_some() {
                    return Err(one(Diagnostic::new(
                        "store.name_exists",
                        format!("`{old}`'s law `{row}` would become `{new_row}`, which is already defined"),
                    )
                    .at_path(&AstPath::root(new))));
                }
                set_name(&tx, Kind::Law, &row, None, &format!("rename to {new_row}"))
                    .map_err(one)?;
                set_name(
                    &tx,
                    Kind::Law,
                    &new_row,
                    Some((lm, &form.to_sexpr().to_string())),
                    &format!("rename from {row}"),
                )
                .map_err(one)?;
                rename_todo(&tx, Kind::Law, &row, &new_row).map_err(one)?;
                rename_lock(&tx, Kind::Law, &row, &new_row).map_err(one)?;
                rename_lock_source(&tx, Kind::Law, &new_row, kind, (old, new), &ops)?;
            }
        }
        // Every other current binding whose source mentions `old` free: terms can be mentioned
        // by terms, specs and laws; data types and effects by everything.
        let scopes: &[Kind] = match kind {
            Kind::Term => &[Kind::Term, Kind::Spec, Kind::Law],
            // An assumption names only its term.
            Kind::Data | Kind::Effect => {
                &[Kind::Data, Kind::Effect, Kind::Term, Kind::Spec, Kind::Law]
            }
            Kind::Spec | Kind::Law | Kind::Assumption => &[],
        };
        for &k in scopes {
            for (n, _) in names(&tx, k).map_err(one)? {
                if k == kind && n == new {
                    continue;
                }
                let (src, renamed) = if k.is_prop() {
                    rename_lock_source(&tx, k, &n, kind, (old, new), &ops)?;
                    let form = stored_prop_form(&tx, k, &n).map_err(one)?;
                    let r = renamed_prop(&form, kind, old, new, &n, &ops).map_err(one)?;
                    (form.to_sexpr().to_string(), r.to_sexpr().to_string())
                } else {
                    let form = stored_form(&tx, k, &n).map_err(one)?;
                    let r = renamed_form(&form, kind, old, new, &n, &ops).map_err(one)?;
                    (form.to_sexpr().to_string(), r.to_sexpr().to_string())
                };
                if renamed != src {
                    set_name_source(&tx, k, &n, &renamed).map_err(one)?;
                }
            }
        }
        if let Some(w) = watch {
            w.after(&tx).map_err(one)?;
        }
        if kind == Kind::Term {
            refuse_opaque_moves(&tx, &moved_forms)?;
        }
        // TH1's todo entries name definitions: they follow the rename.
        crate::holes::refresh(&tx).map_err(one)?;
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
        // A spec row `target/prop` moves with its target, and an effect law `E/L` with E.
        let moved = |kind: Kind, n: &str| -> Option<String> {
            match kind {
                Kind::Spec => moved_name(spec_target(n)).map(|t| prop_name(&t, prop_part(n))),
                Kind::Law if n.contains('/') => {
                    moved_name(spec_target(n)).map(|t| prop_name(&t, prop_part(n)))
                }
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
        // As a batch of `rename`s: a locked law is never renamed, nor a definition with locked
        // spec rows or a locked assumption, so either keeps the whole namespace put (checked
        // before anything is written). Spec rows and assumptions are checked by the name they
        // follow, once each: their definition may not exist yet (a spec before its code).
        let mut locked = Vec::new();
        let mut targets = HashSet::new();
        for (kind, from, _, _) in &moves {
            let target = match kind {
                Kind::Term | Kind::Assumption | Kind::Effect => Some(from.as_str()),
                Kind::Spec => Some(spec_target(from)),
                Kind::Law if from.contains('/') => Some(spec_target(from)),
                _ => None,
            };
            let refused = match target {
                _ if *kind == Kind::Law && !from.contains('/') => {
                    refuse_locked_rename(&tx, *kind, from)
                }
                Some(t) if targets.insert(t) => refuse_locked_target_rename(&tx, t),
                _ => Ok(()),
            };
            if let Err(d) = refused {
                locked.push(d);
            }
        }
        if !locked.is_empty() {
            return Err(locked);
        }
        // A type and its via functions move together, or neither does (A1.3).
        if let Some(d) = crate::via::refuse_split(&tx, &moved_name).map_err(one)? {
            return Err(one(d));
        }
        // A moved data type's canonical name may move to a twin (A1.5).
        let watch = crate::via::Watch::before(
            &tx,
            moves
                .iter()
                .filter(|(k, ..)| *k == Kind::Data)
                .map(|(.., m)| *m),
            &moves
                .iter()
                .filter(|(k, ..)| *k == Kind::Term)
                .map(|(_, n, ..)| n.as_str())
                .collect::<Vec<_>>(),
        )
        .map_err(one)?;
        // A moved name keeps its last segment, which `define` already kept off built-in names,
        // but check rather than trust that.
        for (kind, from, to, _) in &moves {
            let what = match kind {
                Kind::Data | Kind::Effect => "type",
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
                Kind::Data | Kind::Effect => &[Kind::Data, Kind::Effect],
                Kind::Term => &[Kind::Term, Kind::Law],
                Kind::Spec => &[Kind::Spec, Kind::Law],
                Kind::Law => &[Kind::Law, Kind::Term, Kind::Spec],
                Kind::Assumption => &[Kind::Assumption],
            };
            for &k in clashes {
                if get_name(&tx, k, to).map_err(one)?.is_some() {
                    let what = match k {
                        Kind::Data => "a data type",
                        Kind::Effect => "an effect",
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
        // Constructors and operations aren't names of their own, so check them against the
        // environment. An operation shares the term namespace (H4).
        let env = load_view(&tx, &[]).map_err(one)?.env;
        let ctors: HashSet<&String> = env.ctors.keys().collect();
        for c in &ctors {
            if let Some(to) = moved_name(c) {
                if ctors.contains(&to) {
                    return Err(one(taken(&to, "a constructor")));
                }
                reserved(&to, "constructor").map_err(one)?;
            }
        }
        for o in env.ops.keys() {
            if let Some(to) = moved_name(o) {
                if env.ops.contains_key(&to) {
                    return Err(one(taken(&to, "an operation")));
                }
                if env.globals.contains_key(&to) {
                    return Err(one(taken(&to, "a definition")));
                }
                if get_name(&tx, Kind::Law, &to).map_err(one)?.is_some() {
                    return Err(one(taken(&to, "a law")));
                }
                reserved(&to, "operation").map_err(one)?;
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
        // The forms the rename rewrites, as rewritten, for the opaque rule (A9).
        let mut rewritten: Vec<Form> = Vec::new();
        for kind in Kind::ALL {
            for (n, _) in names(&tx, kind).map_err(one)? {
                let (src, to) = if kind.is_prop() || kind == Kind::Assumption {
                    let form = stored_prop_form(&tx, kind, &n).map_err(one)?;
                    let to =
                        map_form(&form, &mut rename).expect("renaming a namespace never fails");
                    (form.to_sexpr().to_string(), to)
                } else {
                    let form = stored_form(&tx, kind, &n).map_err(one)?;
                    let to = map_top(&form, &mut rename).expect("renaming a namespace never fails");
                    (form.to_sexpr().to_string(), Form::Top(to))
                };
                let new_src = to.to_sexpr().to_string();
                if new_src != src {
                    rewritten.push(to);
                }
                sources.insert((kind, n), (src, new_src));
            }
        }
        // A pending conformance row (only a todo entry) moves with its handler, and follows its
        // effect, as in `rename`.
        for (row, effect) in pending_conformances(&tx).map_err(one)? {
            if let Some(to) = moved(Kind::Law, &row) {
                rename_todo(&tx, Kind::Law, &row, &to).map_err(one)?;
                rename_pending(&tx, &row, &to).map_err(one)?;
            }
            if let Some(to) = moved_name(&effect) {
                rename_pending_effect(&tx, &effect, &to).map_err(one)?;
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
        watch.after(&tx).map_err(one)?;
        refuse_opaque_moves(&tx, &rewritten)?;
        // TH1's todo entries name definitions: they follow the moves.
        crate::holes::refresh(&tx).map_err(one)?;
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

    /// The shortest prefix of `h`'s hex that no other stored member's hash starts with, at
    /// least 8 digits (A1 §2.7, H-4). `lookup` resolves it back to `h`.
    pub fn short_hash(&self, h: &Hash) -> Result<String, Diagnostic> {
        let hex = h.to_string();
        let neighbours = crate::db::hash_neighbours(&self.conn, h)?;
        let n = needed_len(&hex, neighbours.iter().map(|o| o.to_string()));
        Ok(hex[..n].to_string())
    }

    /// Finds the member `name` refers to: a current name, a display name `Name#prefix` (a member
    /// first stored as `Name` whose hash starts with the hex `prefix`), or a hex hash or hash
    /// prefix of at least 8 digits (`PREFIX`, `#PREFIX`), alone for member 0 of its group or as
    /// `PREFIX:N` for member N. Names are tried first. The third element is `name` when it is a
    /// current name.
    fn lookup(&self, name: &str) -> Result<(Kind, MemberRef, Option<String>), Diagnostic> {
        if let Some(m) = get_name(&self.conn, Kind::Term, name)? {
            return Ok((Kind::Term, m, Some(name.to_string())));
        }
        for kind in [Kind::Data, Kind::Effect] {
            if let Some(m) = get_name(&self.conn, kind, name)? {
                return Ok((kind, m, Some(name.to_string())));
            }
        }
        for kind in [Kind::Spec, Kind::Law] {
            if let Some(m) = get_name(&self.conn, kind, name)? {
                return Ok((kind, m, Some(name.to_string())));
            }
        }
        if let Some((display, prefix)) = name.split_once('#').filter(|(d, _)| !d.is_empty()) {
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
                    // Listed as the hash path lists them: at most `MAX_CANDIDATES`, each
                    // member's short hash (with its index when not 0) and its name.
                    let candidates: Vec<String> = found
                        .iter()
                        .take(MAX_CANDIDATES)
                        .map(|(kind, m)| {
                            let short = match m.idx {
                                0 => self.short_hash(&m.hash)?,
                                i => format!("{}:{i}", self.short_hash(&m.hash)?),
                            };
                            Ok(format!("{short} ({})", member_name(&self.conn, *kind, *m)?))
                        })
                        .collect::<Result<_, Diagnostic>>()?;
                    let more = if found.len() > MAX_CANDIDATES {
                        ", and more"
                    } else {
                        ""
                    };
                    Err(Diagnostic::new(
                        "store.ambiguous",
                        format!(
                            "`{name}` matches several members: {}{more}",
                            candidates.join(", ")
                        ),
                    )
                    .at_path(&AstPath::root(name))
                    .hint("use a longer hash prefix, or the full hash"))
                }
            };
        }
        let Some((hex, idx)) = hash_ref(name) else {
            return Err(not_found(&self.conn, name));
        };
        let found = crate::db::hashes_with_prefix(&self.conn, hex, MAX_CANDIDATES + 1)?;
        let label = |h: &Hash| -> Result<String, Diagnostic> {
            let m = MemberRef { hash: *h, idx: 0 };
            let kind = member(&self.conn, m)?
                .ok_or_else(|| internal(format!("missing member {h:?}/0")))?
                .kind;
            Ok(format!(
                "{} ({})",
                self.short_hash(h)?,
                member_name(&self.conn, kind, m)?
            ))
        };
        if let Some(hash) = resolve_prefix(name, &found, label)? {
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
            Kind::Spec | Kind::Law => {
                let (defs, requires) = crate::view::load_term_group_tagged(&self.conn, m.hash)?;
                defs.get(m.idx as usize)
                    .and_then(|d| def_scheme(d, m.hash, view.ty_names()).ok())
                    .map(|s| shown_prop_type(kind, requires, &s))
                    .unwrap_or_default()
            }
            Kind::Assumption => String::new(),
            Kind::Data => match view.env.data(&name).filter(|_| current) {
                Some(d) => data_text(&name, d.params.len(), &info_options(d)),
                // An old version (`Name#hash`): from its stored group.
                None => {
                    let d = load_data_group(&self.conn, m.hash)?
                        .into_iter()
                        .nth(m.idx as usize)
                        .ok_or_else(|| internal("member index out of range"))?;
                    data_text(&name, d.params as usize, &d.options)
                }
            },
            Kind::Effect => {
                let params = if current {
                    effect_params(&stored_form(&self.conn, kind, &name)?)
                } else {
                    let n = load_effect(&self.conn, m.hash)?.params;
                    (0..n as usize).map(alang_types::letter_name).collect()
                };
                effect_head(&name, &params)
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
    pub(crate) fn items_sorted(
        &self,
        view: &View,
        ms: Vec<MemberRef>,
    ) -> Result<Vec<Item>, Diagnostic> {
        let mut out = Vec::new();
        for m in ms {
            out.extend(self.items_of(view, m)?);
        }
        out.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(out)
    }

    pub fn view(&self, name: &str) -> Result<Viewed, Diagnostic> {
        self.view_in(&load_view(&self.conn, &[])?, name)
    }

    /// `view` with the environment already loaded.
    pub(crate) fn view_in(&self, view: &View, name: &str) -> Result<Viewed, Diagnostic> {
        let (kind, m, current) = self.lookup(name)?;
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
        let mut holes = Vec::new();
        let source = match &current {
            // A current term's holes are reported against its text (TH1).
            Some(n) if kind == Kind::Term => {
                let form = stored_form(&self.conn, kind, n)?;
                let (text, ns) = display_source_in(&scope, n, &Form::Top(form.clone()));
                let shown = crate::holes::Shown {
                    text: &text,
                    ns: &ns,
                };
                holes = crate::holes::view_infos(&self.conn, &scope, n, &form, shown)?;
                text
            }
            Some(n) => display_form(&self.conn, &scope, kind, n)?,
            // Laid out as `view` lays out a current name's text, but with the stored full names
            // (it has no name to shorten against); the raw text if it does not parse.
            None => {
                let src = member(&self.conn, m)?
                    .ok_or_else(|| internal("missing member row"))?
                    .source;
                match parse_forms(&src).as_deref() {
                    Ok([form]) => print_in(form, ""),
                    _ => src,
                }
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
        let item = self.item_with_notes(view, m, kind, current, notes.map_or(0, |s| s.count))?;
        Ok(Viewed {
            item,
            source,
            notes,
            spec,
            holes,
        })
    }

    /// How export would print NAME's stored def with annotation `ann` (C6 spec §6): the stored
    /// form with `DefDecl.ann` set, through `display_source`. `ann` uses full names, as stored
    /// forms and `Item.type_text` do; the printed text shortens them as `view` does.
    pub fn annotated_source(&self, name: &str, ann: &SType) -> Result<String, Diagnostic> {
        let view = load_view(&self.conn, &[])?;
        let scope = Scope::from_env(&view.env);
        let mut form = stored_form(&self.conn, Kind::Term, name)?;
        match &mut form {
            TopLevel::Def(d) => d.ann = Some(ann.clone()),
            _ => return Err(internal(format!("`{name}` is not a definition"))),
        }
        Ok(display_source(&scope, name, &Form::Top(form)))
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

    /// The current names `l` shows whose full name contains `needle` (case-sensitive), sorted.
    pub fn find_names(
        &self,
        needle: &str,
        l: &crate::libs::Listing,
    ) -> Result<Vec<Item>, Diagnostic> {
        let mut items: Vec<Item> = self
            .list(l)?
            .into_iter()
            .filter(|i| i.name.contains(needle))
            .collect();
        items.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(items)
    }

    /// `find_typed` with its items limited to the names `l` shows. The pattern's type names
    /// resolve as in `define` inside `l.namespace` (so its internal names resolve there too).
    pub fn find_in(
        &self,
        pattern: &str,
        l: &crate::libs::Listing,
    ) -> Res<(Vec<Item>, Vec<Builtin>)> {
        let view = load_view(&self.conn, &[]).map_err(one)?;
        self.find_shown(&view, pattern, l)
    }

    /// A bare-token `find` (DX1 §3) over one view load: with `typed`, `find_in`'s answer for
    /// `pattern` (kept as a result, since a bare word may not read as a type), and the builtins
    /// whose name contains it, as `builtins_named`. Errs only if the view does not load.
    pub fn find_bare_in(
        &self,
        pattern: &str,
        l: &crate::libs::Listing,
        typed: bool,
    ) -> Result<BareFind, Diagnostic> {
        let view = load_view(&self.conn, &[])?;
        Ok(BareFind {
            typed: typed.then(|| self.find_shown(&view, pattern, l)),
            named: builtins_named_in(&view, pattern),
        })
    }

    /// `find_in` over `view`.
    fn find_shown(
        &self,
        view: &View,
        pattern: &str,
        l: &crate::libs::Listing,
    ) -> Res<(Vec<Item>, Vec<Builtin>)> {
        let (items, builtins) =
            self.find_typed_view(view, pattern, l.namespace.as_deref().unwrap_or(""))?;
        Ok((
            items
                .into_iter()
                .filter(|i| l.shows(i.kind, &i.name))
                .collect(),
            builtins,
        ))
    }

    /// The definitions with holes that the term `main` reaches (itself included), each with
    /// its holes, as `name (?1, ?acc)` (TH1, `build.has_holes`). Empty when `main` names no
    /// stored term: a builtin or a prelude function, which hold no holes.
    pub fn holes_reachable(&self, main: &str) -> Result<Vec<String>, Diagnostic> {
        match get_name(&self.conn, Kind::Term, main)? {
            Some(m) => crate::holes::reached_labelled(&self.conn, m),
            None => Ok(Vec::new()),
        }
    }

    /// Whether the current `name` of `kind` holds or reaches a definition with holes through
    /// `deps` (TH1): `check` skips what does. False for a name that is not bound.
    pub fn reaches_holes(&self, kind: Kind, name: &str) -> Result<bool, Diagnostic> {
        match get_name(&self.conn, kind, name)? {
            Some(m) => self.member_reaches_holes(m),
            None => Ok(false),
        }
    }

    /// [`Codebase::reaches_holes`] for member `m`: a primary-key lookup. An unnamed law (a
    /// round-trip law, A8) is asked by its member.
    pub fn member_reaches_holes(&self, m: MemberRef) -> Result<bool, Diagnostic> {
        crate::holes::reaches_any(&self.conn, m)
    }

    /// The members of `ms` that hold holes themselves, labelled as `holes_reachable` labels
    /// them (TH1). `build` asks it of what it lowered, which takes in the via functions that
    /// `deps` doesn't.
    pub fn holes_among(
        &self,
        ms: impl IntoIterator<Item = MemberRef>,
    ) -> Result<Vec<String>, Diagnostic> {
        crate::holes::holed_labelled(&self.conn, ms)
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

    /// What member `m` refers to directly (a property's member included), as `dependencies`.
    pub fn member_dependencies(&self, m: MemberRef) -> Result<Vec<Item>, Diagnostic> {
        let view = load_view(&self.conn, &[])?;
        self.items_sorted(&view, dependencies(&self.conn, m)?)
    }

    /// The members `m` refers to directly, from the dependency rows alone (no names or types):
    /// cheap enough to walk the reference graph with.
    pub fn member_refs(&self, m: MemberRef) -> Result<Vec<MemberRef>, Diagnostic> {
        dependencies(&self.conn, m)
    }

    /// Every change to what `name` pointed at, oldest first. A name never bound that `lookup`
    /// resolves (a hash prefix, a display name) gives the history of its member's current name;
    /// `store.not_found` if the member has none (A1 T9). A name nothing resolves has none.
    pub fn history(&self, name: &str) -> Result<Vec<LogEntry>, Diagnostic> {
        let entries = log(&self.conn, name)?;
        if !entries.is_empty() {
            return Ok(entries);
        }
        match self.lookup(name) {
            // Never bound: no entries (the `history` tool says `store.not_found`).
            Err(d) if d.code == "store.not_found" => Ok(entries),
            Err(d) => Err(d),
            Ok((_, _, Some(_))) => Ok(entries),
            Ok((kind, m, None)) => match current_name(&self.conn, kind, m)? {
                Some(n) => log(&self.conn, &n),
                None => Err(Diagnostic::new(
                    "store.not_found",
                    format!("no current name is bound to `{name}`, so it has no history"),
                )
                .at_path(&AstPath::root(name))
                .hint(match crate::prelude::prelude_name(m) {
                    Some(n) => format!("it is the built-in type `{n}`"),
                    None => "`view` shows its source; `history` takes a name it had".to_string(),
                })),
            },
        }
    }

    /// Current definitions whose type can be instantiated to `pattern`, one item per matching
    /// name, sorted by name. Leading `forall`s on the pattern are ignored, so a printed type can
    /// be used as a pattern; a nested `forall` is an error. The pattern's type variables are
    /// rigid, but they can be flagged first-order, as annotation variables are, so `(-> a String)`
    /// matches a definition that needs a first-order `a`. Type names resolve as in `define`: a
    /// unique suffix such as `Shape` is enough.
    pub fn find(&self, pattern: &str) -> Res<Vec<Item>> {
        Ok(self.find_typed(pattern)?.0)
    }

    /// `find`, with the builtins whose type matches too, in name order (DX1 §3).
    pub fn find_typed(&self, pattern: &str) -> Res<(Vec<Item>, Vec<Builtin>)> {
        self.find_typed_in(pattern, "")
    }

    /// `find_typed` with the pattern's type names resolved as code in namespace `ns` would
    /// resolve them (`""` for the root).
    fn find_typed_in(&self, pattern: &str, ns: &str) -> Res<(Vec<Item>, Vec<Builtin>)> {
        let view = load_view(&self.conn, &[]).map_err(one)?;
        self.find_typed_view(&view, pattern, ns)
    }

    /// `find_typed_in` over `view`.
    fn find_typed_view(
        &self,
        view: &View,
        pattern: &str,
        ns: &str,
    ) -> Res<(Vec<Item>, Vec<Builtin>)> {
        let mut pat = parse_type(pattern).map_err(one)?;
        while let SType::Forall(_, body) = pat {
            pat = *body;
        }
        let scope = Scope::from_env(&view.env);
        let pat = crate::resolve::resolver_in(&scope, ns).resolve_type(&pat)?;
        let vars = var_kinds(&view.env, &pat);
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
                out.push(self.item(view, m, Kind::Term, Some(name)).map_err(one)?);
            }
        }
        let mut builtins = Vec::new();
        for (name, scheme) in &view.env.builtins {
            let mut tvs = Tvs::new();
            let pat_ty = convert(&mut tvs).map_err(one)?;
            let (inst, _) = tvs.instantiate(scheme, 1);
            if tvs.unify(&view.env, &inst, &pat_ty).is_ok() {
                builtins.push(Builtin::new(name, scheme));
            }
        }
        Ok((out, builtins))
    }

    /// The builtins whose name contains `needle` (case-sensitive), by name (DX1 §3).
    /// Its builtins are those `find_typed` unifies against: the image view's.
    pub fn builtins_named(&self, needle: &str) -> Result<Vec<Builtin>, Diagnostic> {
        Ok(builtins_named_in(&load_view(&self.conn, &[])?, needle))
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

    /// The names with a stored todo entry (holes' aside) that the expression `def` reaches
    /// through stored dependencies: its own references, definitions, data types and effects, are
    /// the roots, as a stored definition's `deps` would be. References a splice generates when
    /// the expression is expanded are not roots. Nothing is walked when no such entry is stored.
    pub fn stale_reached(&self, def: &HDef) -> Result<Vec<Stale>, Diagnostic> {
        let group = Hash([0; 32]);
        let roots = term_refs(def, group)
            .into_iter()
            .chain(term_effect_refs(def, group).into_iter().map(effect_member));
        self.stale_from_members(roots)
    }

    /// As `stale_reached`, from the members `names` are bound to (`lookup`'s names: a replay's
    /// property and implementation), those members included. A name bound to nothing adds no root.
    pub fn stale_from_names(&self, names: &[&str]) -> Result<Vec<Stale>, Diagnostic> {
        let mut roots = Vec::new();
        for name in names {
            match self.lookup(name) {
                Ok((_, m, _)) => roots.push(m),
                Err(d) if d.code == "store.not_found" => {}
                Err(d) => return Err(d),
            }
        }
        self.stale_from_members(roots)
    }

    /// As `stale_reached`, from the definition `main` names, as `holes_reachable` resolves it:
    /// build's check. Empty when `main` is no stored definition (a builtin or prelude function).
    pub fn stale_from_main(&self, main: &str) -> Result<Vec<Stale>, Diagnostic> {
        match get_name(&self.conn, Kind::Term, main)? {
            Some(m) => self.stale_from_members([m]),
            None => Ok(Vec::new()),
        }
    }

    /// The stored todo names (holes' aside) that `roots` reach, roots included, sorted by name.
    /// The walk goes backwards, from each todo name's member over its dependents, so its cost
    /// follows the todo set, not the code the roots reach (std, say).
    pub fn stale_from_members(
        &self,
        roots: impl IntoIterator<Item = MemberRef>,
    ) -> Result<Vec<Stale>, Diagnostic> {
        // A hole's entries (`type.hole`, `type.hole_dependency`) hold the current code, not a
        // version from before a change: `eval.hole` and `build.has_holes` speak for them.
        let mut stored = todos(&self.conn)?;
        stored.retain(|(_, _, r)| !crate::holes::is_hole_reason(r));
        if stored.is_empty() {
            return Ok(Vec::new());
        }
        let roots: HashSet<MemberRef> = roots.into_iter().collect();
        let mut out = Vec::new();
        for (kind, name, reason) in stored {
            let Some(m) = get_name(&self.conn, kind, &name)? else {
                continue;
            };
            if reaching(&self.conn, m)?.iter().any(|r| roots.contains(r)) {
                out.push(Stale { kind, name, reason });
            }
        }
        out.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(out)
    }

    /// Names that need work: those an update left broken (stored), then those the checks
    /// implicate (derived from cached results; see `check_todos`).
    pub fn todo(&self) -> Result<Vec<TodoItem>, Diagnostic> {
        let stored = todos(&self.conn)?;
        // A term's own `type.hole` entry carries its holes' reports, as `view` shows them.
        let holed: Vec<String> = stored
            .iter()
            .filter(|(k, _, r)| *k == Kind::Term && crate::holes::is_own_hole_reason(r))
            .map(|(_, n, _)| n.clone())
            .collect();
        let mut infos = if holed.is_empty() {
            HashMap::new()
        } else {
            let scope = Scope::from_env(&load_view(&self.conn, &[])?.env);
            crate::holes::todo_infos(&self.conn, &scope, &holed)
        };
        let mut out: Vec<TodoItem> = stored
            .into_iter()
            .map(|(kind, name, reason)| TodoItem {
                holes: match kind {
                    Kind::Term => infos.remove(&name).unwrap_or_default(),
                    _ => Vec::new(),
                },
                kind,
                name,
                reason,
                fix: None,
            })
            .collect();
        self.attach_fixes(&mut out);
        out.extend(self.check_todos()?);
        out.extend(crate::locks::drift_todos(&self.conn)?);
        Ok(out)
    }

    /// Every current name with its source as `view` shows it (a `(namespace …)` header and short
    /// names): data types, terms, laws, assumptions, then specs (one form per specified
    /// definition), each sorted by name. Names under a mounted library (for a spec, its target)
    /// are left out: export writes each library as a bundle instead (plan D16). Fails with
    /// `export.todo_pending` while todo has entries other than TH1's (`type.hole`,
    /// `type.hole_dependency`), because those names point at old, unnamed members that source
    /// text cannot express, and with `export.unprintable` when a source
    /// would not read back as its stored form.
    pub fn sources(&self) -> Result<Vec<Source>, Diagnostic> {
        // A definition waiting for a fill (TH1) has a current source: it exports as it is.
        let mut pending = todos(&self.conn)?;
        pending.retain(|(_, _, reason)| !crate::holes::is_hole_reason(reason));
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
        let effect_laws = effect_law_rows(&self.conn)?;
        let mut out = Vec::new();
        let mut unprintable = Vec::new();
        for kind in [
            Kind::Data,
            Kind::Effect,
            Kind::Term,
            Kind::Law,
            Kind::Assumption,
        ] {
            for (name, _) in names(&self.conn, kind)? {
                if mounted(&name) {
                    continue;
                }
                let form = match kind {
                    // Written inside their effect.
                    Kind::Law if effect_laws.contains(&name) => continue,
                    Kind::Law | Kind::Assumption => stored_prop_form(&self.conn, kind, &name)?,
                    Kind::Effect => Form::Top(effect_with_laws(&self.conn, &name)?),
                    _ => Form::Top(stored_form(&self.conn, kind, &name)?),
                };
                let source = display_source(&scope, &name, &form);
                // As `pack` checks a bundle: export must not write text that imports differently
                // or not at all (a `geo.do` printed at the root can't use `geo.internal.…`).
                // These are user names, so they read back with the reservation, as import reads
                // them; a mounted library is packed instead, without it (`row.is_none()` there).
                if let Err(why) = crate::libs::reads_back(&scope, &source, &form, true) {
                    unprintable.push(format!("`{name}` ({why})"));
                    continue;
                }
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
            let Some(spec) = crate::props::spec_form(&self.conn, &t)? else {
                continue;
            };
            let form = Form::Spec(spec);
            let source = display_source(&scope, &t, &form);
            if let Err(why) = crate::libs::reads_back(&scope, &source, &form, true) {
                unprintable.push(format!("the spec of `{t}` ({why})"));
                continue;
            }
            out.push(Source {
                kind: Kind::Spec,
                name: t,
                source,
            });
        }
        if !unprintable.is_empty() {
            return Err(Diagnostic::new(
                "export.unprintable",
                format!(
                    "these can't be written so that they read back the same: {}",
                    unprintable.join(", ")
                ),
            )
            .hint(UNPRINTABLE_HINT));
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::locks::{LockState, all_locks};

    #[test]
    fn a_short_hash_differs_from_its_neighbours_in_at_least_8_digits() {
        let hex = "abcdef0123456789".repeat(4);
        let o = |s: &str| s.to_string();
        assert_eq!(needed_len(&hex, std::iter::empty()), 8);
        assert_eq!(needed_len(&hex, [o("ff")].into_iter()), 8);
        assert_eq!(needed_len(&hex, [o("abcdef01ff")].into_iter()), 9);
        // Equal first 9 digits: 10 are needed.
        assert_eq!(needed_len(&hex, [o("ab"), o("abcdef012f")].into_iter()), 10);
        assert_eq!(needed_len(&hex, [hex.clone()].into_iter()), 64);
    }

    #[test]
    fn a_prefix_resolves_to_one_hash_or_lists_the_candidates() {
        let h = |b: u8| Hash([b; 32]);
        let label = |x: &Hash| Ok(format!("{} (f{})", x.short(), x.0[0]));
        assert_eq!(resolve_prefix("0101", &[], label).unwrap(), None);
        assert_eq!(resolve_prefix("0101", &[h(1)], label).unwrap(), Some(h(1)));
        let d = resolve_prefix("0101", &[h(1), h(2)], label).unwrap_err();
        assert_eq!(d.code, "store.ambiguous");
        assert!(d.message.contains("01010101 (f1), 02020202 (f2)"), "{d:?}");
        assert!(!d.message.contains("more"), "{d:?}");
        let eleven: Vec<Hash> = (1..=11).map(h).collect();
        let d = resolve_prefix("0101", &eleven, label).unwrap_err();
        assert!(d.message.contains("0a0a0a0a (f10)"), "{d:?}");
        assert!(!d.message.contains("(f11)"), "at most 10 candidates: {d:?}");
        assert!(d.message.ends_with("and more"), "{d:?}");
    }

    #[test]
    fn row_widened_compares_arrows_written_without_bang() {
        let t = |s: &str| alang_syntax::parse_type(s).unwrap();
        assert!(row_widened(
            &t("(-> Int String)"),
            &t("(-> Int (! [exn] String))")
        ));
        assert!(!row_widened(&t("(-> Int String)"), &t("(-> Int String)")));
        assert!(!row_widened(
            &t("(-> Int (! [exn] String))"),
            &t("(-> Int (! [exn] String))")
        ));
        assert!(row_widened(
            &t("(-> (-> Int Int) Int)"),
            &t("(-> (-> Int Int) (! [div] Int))")
        ));
        assert!(!row_widened(
            &t("(forall (a) (-> a a))"),
            &t("(forall (a) (-> a a))")
        ));
        assert!(!row_widened(
            &t("(-> (-> Int Int) Int)"),
            &t("(forall (e) (-> (-> Int (! e Int)) (! e Int)))")
        ));
    }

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

    /// A canonical-name move re-validates the type's options under the new name, and an invalid
    /// result refuses the rename (A1.4). The twin's function lost the assumption that made it
    /// a valid generate-via behind the store's back, as an image could hold.
    #[test]
    fn a_canonical_name_move_to_an_invalid_twin_is_refused() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define(
            "(namespace geo)\n(def shape-of (fn (r) (Circle r)))\n\
             (data Shape (opaque) (generate-via shape-of) (Circle Int))",
        )
        .unwrap();
        c.define(
            "(namespace zz)\n(def shape-of (fn (r) (if (> r 100) (shape-of (- r 2)) (Circle r))))\n\
             (assume-total shape-of)\n(data Shape (opaque) (generate-via shape-of) (Circle Int))",
        )
        .unwrap();
        set_name(&c.conn, Kind::Assumption, "zz.shape-of", None, "test").unwrap();
        // `zz.Shape` ranks before `zzz.Shape`, so it would become the canonical name.
        let ds = c.rename_namespace("geo", "zzz").unwrap_err();
        assert_eq!(ds[0].code, "type.bad_generate_via", "{ds:?}");
        assert!(
            ds[0].hint.as_deref().unwrap().contains("canonical name"),
            "{ds:?}"
        );
        assert!(c.view("geo.Shape").is_ok());
    }

    /// A drifted lock whose row is gone stays where it is with its approved source, as `rename`
    /// leaves one, and doesn't stop the namespace moving (a live locked row would refuse it).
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
            // Only `q` is locked: a live locked row would refuse the rename (review R2).
            c.lock("geo.f/q").unwrap();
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
        assert!(c.view("shapes.f").is_ok());
    }

    /// A handler's conformance rows gone, their locks stay; unlocking the handler releases them.
    #[test]
    fn unlocking_a_handler_releases_the_locks_of_its_gone_conformance_rows() {
        let mut c = Codebase::open_in_memory().unwrap();
        c.define(
            "(effect Ask (ask : (-> Int)) (law same (fn () (eq (ask) (ask)))) \
             (law one (fn () (eq (ask) 1))))\n\
             (def with-ask (fn (th) (handle (th unit) (ask (k) (k 1)))))\n\
             (conforms with-ask Ask)",
        )
        .unwrap();
        c.lock("with-ask").unwrap();
        for row in ["with-ask/one", "with-ask/same"] {
            set_name(&c.conn, Kind::Law, row, None, "test").unwrap();
        }
        assert_eq!(
            c.unlock("with-ask").unwrap(),
            ["with-ask/one", "with-ask/same"]
        );
        assert!(all_locks(&c.conn).unwrap().is_empty());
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
