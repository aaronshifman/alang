//! Specs' properties and laws. Each property is checked as a standalone expression, hashed as a
//! one-member definition group, and bound in its own namespace: `Kind::Spec` rows are named
//! `target/prop`, `Kind::Law` rows by the law's name. A spec's property takes the implementation
//! under test as its first parameter, so its hash never depends on the implementation.

use std::collections::{BTreeMap, HashMap};

use alang_syntax::{
    AstPath, Diagnostic, EffRow, Expr, Form, LawDecl, PropDecl, RefinesDecl, SpecDecl, TopLevel,
    Type as SType, parse_forms, prop_name,
};
use alang_types::{
    CheckedDef, Env, Holes, Position, Scheme, Tvs, Ty, annotation, annotation_scheme,
    check_expr_at, elaborate_refines, generatable, property_params, subst_gen, subst_scheme,
    type_text,
};
use rusqlite::Connection;

use crate::codebase::{Codebase, Item, Moved, TodoItem};
use crate::convert::Ctx;
use crate::db::*;
use crate::decode::decode_term_group;
use crate::group::{HashedGroup, hash_term_group};
use crate::hash::Hash;
use crate::hir::HDef;
use crate::refs::term_refs;
use crate::resolve::{Scope, display_source};
use crate::view::{View, load_view};

type Res<T> = Result<T, Vec<Diagnostic>>;

/// One property, checked and hashed, not yet stored.
pub(crate) struct PreparedProp {
    pub kind: Kind,
    /// `target/prop` for a spec's property; the law's name for a law.
    pub name: String,
    /// The source stored with the name: the law, or the spec with only this property.
    pub source: String,
    pub group: HashedGroup<HDef>,
    pub checked: CheckedDef,
    /// The tag its group bytes start with.
    pub tag: &'static [u8],
    /// For a `refines`, the positions ABS maps.
    pub mapped: Option<Vec<Position>>,
}

impl PreparedProp {
    /// The refinement report for a `refines` law; `None` for any other property.
    pub fn refinement(&self) -> Option<crate::codebase::Refinement> {
        self.mapped.as_ref().map(|m| crate::codebase::Refinement {
            law: self.name.clone(),
            mapped: m.iter().map(|p| p.to_string()).collect(),
        })
    }

    pub fn member(&self) -> MemberRef {
        MemberRef {
            hash: self.group.hash,
            idx: 0,
        }
    }

    pub fn item(&self) -> Item {
        Item {
            kind: self.kind,
            name: self.name.clone(),
            hash: self.group.hash,
            idx: 0,
            type_text: shown_prop_type(self.kind, &self.checked.scheme),
            // Specs and laws take no notes.
            notes: 0,
            matched_notes: Vec::new(),
        }
    }
}

pub(crate) const SPEC_TAG: &[u8] = b"alang-spec\0";
pub(crate) const LAW_TAG: &[u8] = b"alang-law\0";
/// A law written as `(refines …)`: its own tag, so it never shares a member (and so a source)
/// with the hand-written law it elaborates to.
pub(crate) const REFINES_TAG: &[u8] = b"alang-refines\0";

/// What a property group's stored bytes start with, so a property never shares a hash (or
/// member) with a definition or a property of the other kind.
pub(crate) fn prop_tag(kind: Kind) -> &'static [u8] {
    match kind {
        Kind::Spec => SPEC_TAG,
        Kind::Law => LAW_TAG,
        _ => unreachable!("only properties are tagged"),
    }
}

/// A property group's bytes without their tag, or `None` if the tag is not one of `kind`'s.
pub(crate) fn strip_prop_tag(kind: Kind, bytes: &[u8]) -> Option<&[u8]> {
    match kind {
        Kind::Spec => bytes.strip_prefix(SPEC_TAG),
        Kind::Law => bytes
            .strip_prefix(LAW_TAG)
            .or_else(|| bytes.strip_prefix(REFINES_TAG)),
        _ => None,
    }
}

/// How a property's type is shown: a spec's property without its first parameter (the
/// implementation under test, which the user never writes).
pub(crate) fn shown_prop_type(kind: Kind, scheme: &Scheme) -> String {
    let ty = match (&scheme.ty, kind) {
        (Ty::Fun(_, _, rest), Kind::Spec) => (**rest).clone(),
        (t, _) => t.clone(),
    };
    type_text(
        &Scheme {
            vars: scheme.vars.clone(),
            rows: scheme.rows,
            ty,
        }
        .to_surface(),
    )
}

/// The definition a spec row `target/prop` belongs to.
pub(crate) fn spec_target(row: &str) -> &str {
    row.rsplit_once('/').map_or(row, |(t, _)| t)
}

/// The property part of a spec row `target/prop`.
pub(crate) fn prop_part(row: &str) -> &str {
    row.rsplit_once('/').map_or(row, |(_, p)| p)
}

/// `ty` without its `forall`s and with its type variables replaced by `Int`: the instance a
/// spec's properties use the implementation at.
fn int_instance(ty: &SType) -> SType {
    match ty {
        SType::Forall(_, b) => int_instance(b),
        SType::Var(_) => SType::Con("Int".into(), vec![]),
        SType::Con(n, args) => SType::Con(n.clone(), args.iter().map(int_instance).collect()),
        SType::Fun(args, r) => SType::Fun(
            args.iter().map(int_instance).collect(),
            Box::new(int_instance(r)),
        ),
        // A spec's row variables are tested at the empty row, as its type variables at `Int`.
        SType::Eff(r, b) => SType::Eff(
            EffRow {
                labels: r.labels.clone(),
                tail: None,
            },
            Box::new(int_instance(b)),
        ),
    }
}

/// `(fn (TARGET) (let ((TARGET (the T' TARGET))) BODY))`: the property, with the implementation
/// under test as its first parameter.
fn with_self(target: &str, ty: &SType, body: &Expr) -> Expr {
    Expr::Fn(
        vec![target.to_string()],
        Box::new(Expr::Let(
            vec![(
                target.to_string(),
                Expr::The(
                    Box::new(int_instance(ty)),
                    Box::new(Expr::Var(target.to_string())),
                ),
            )],
            Box::new(body.clone()),
        )),
    )
}

/// Replaces the path prefix `from` (a whole number of segments) with `to`.
fn reroot(ds: Vec<Diagnostic>, from: &str, to: &str) -> Vec<Diagnostic> {
    ds.into_iter()
        .map(|mut d| {
            if let Some(p) = &d.path
                && (p == from || p.starts_with(&format!("{from}/")))
            {
                d.path = Some(format!("{to}{}", &p[from.len()..]));
            }
            d
        })
        .collect()
}

/// Checks, validates and hashes the properties `form` (a spec or a law) defines, against `view`.
pub(crate) fn prepare_props(view: &View, form: &Form) -> Res<Vec<PreparedProp>> {
    match form {
        Form::Top(_) => Err(vec![internal("prepare_props takes a spec or a law")]),
        Form::Law(l) => Ok(vec![prepare_law(view, l)?]),
        Form::Refines(r) => Ok(vec![prepare_refines(view, r)?]),
        Form::Spec(s) => {
            annotation_scheme(&view.env, &s.ty, &AstPath::root(s.name.clone()).ty())
                .map_err(|d| vec![d])?;
            let mut out = Vec::new();
            let mut errs = Vec::new();
            for p in &s.props {
                match prepare_spec_prop(view, s, p) {
                    Ok(pp) => out.push(pp),
                    Err(ds) => errs.extend(ds),
                }
            }
            if errs.is_empty() { Ok(out) } else { Err(errs) }
        }
    }
}

fn prepare_law(view: &View, l: &LawDecl) -> Res<PreparedProp> {
    let root = format!("{}/body", l.name);
    let checked = check_expr_at(&view.env, &l.body, &root)?;
    finish(
        view,
        Kind::Law,
        &l.name,
        Form::Law(l.clone()),
        checked,
        &root,
        prop_tag(Kind::Law),
    )
}

fn prepare_refines(view: &View, r: &RefinesDecl) -> Res<PreparedProp> {
    let refined = elaborate_refines(&view.env, r)?;
    let mut p = finish(
        view,
        Kind::Law,
        &r.name,
        Form::Refines(r.clone()),
        refined.checked,
        &r.name,
        REFINES_TAG,
    )?;
    p.mapped = Some(refined.mapped);
    Ok(p)
}

fn prepare_spec_prop(view: &View, s: &SpecDecl, p: &PropDecl) -> Res<PreparedProp> {
    let name = prop_name(&s.name, &p.name);
    let root = format!("{name}/body");
    let wrapped = with_self(&s.name, &s.ty, &p.body);
    let checked = check_expr_at(&view.env, &wrapped, &root).map_err(|ds| {
        let ds = reroot(
            ds,
            &format!("{root}/fn-body/bind[0]/ann"),
            &format!("{}/type", s.name),
        );
        reroot(ds, &format!("{root}/fn-body/let-body"), &root)
    })?;
    let single = Form::Spec(SpecDecl {
        name: s.name.clone(),
        ty: s.ty.clone(),
        props: vec![p.clone()],
    });
    finish(
        view,
        Kind::Spec,
        &name,
        single,
        checked,
        &root,
        prop_tag(Kind::Spec),
    )
}

fn finish(
    view: &View,
    kind: Kind,
    name: &str,
    form: Form,
    checked: CheckedDef,
    root: &str,
    tag: &'static [u8],
) -> Res<PreparedProp> {
    // A spec's property takes the implementation under test first.
    let has_self = kind == Kind::Spec;
    let path = AstPath::root(root.to_string());
    let ints = vec![Ty::int(); checked.scheme.vars.len()];
    let ty = subst_gen(&checked.scheme.ty, &ints);
    let Some(params) = property_params(&ty, has_self) else {
        let shown = shown_prop_type(kind, &checked.scheme);
        return Err(vec![
            Diagnostic::new(
                "type.mismatch",
                format!("a property must be a function returning Bool, or a Bool; this one has type {shown}"),
            )
            .at_path(&path)
            .expected("(-> T ... Bool)")
            .actual(shown)
            .hint("write it as (fn (x ...) BOOL-EXPR)"),
        ]);
    };
    // All parameters together, exactly as the checker will generate them.
    if let Err((i, why)) = generatable(&view.env, &params) {
        return Err(vec![
            Diagnostic::new(
                "check.ungeneratable",
                format!("parameter {} of `{name}` cannot be generated: {why}", i + 1),
            )
            .at_path(&path)
            .hint("properties take generated inputs; build functions and references inside the property instead"),
        ]);
    }
    let none = HashMap::new();
    let ctx = Ctx {
        data_local: &[],
        term_local: &[],
        data: &none,
        terms: &none,
        external: view,
    };
    let def = ctx
        .def(&checked)
        .map_err(|e| vec![internal(format!("cannot convert `{name}`: {e:?}"))])?;
    let (group, _) = hash_term_group(vec![def]);
    let mut bytes = tag.to_vec();
    bytes.extend_from_slice(&group.bytes);
    let group = HashedGroup {
        hash: Hash::of(&bytes),
        members: group.members,
        bytes,
    };
    Ok(PreparedProp {
        kind,
        name: name.to_string(),
        source: form.to_sexpr().to_string(),
        group,
        checked,
        tag,
        mapped: None,
    })
}

/// Stores a prepared property's group, member and dependencies (its name is bound separately).
pub(crate) fn store_prop(conn: &Connection, p: &PreparedProp) -> DbResult<()> {
    let h = p.group.hash;
    if group(conn, &h)?.is_none() {
        decode_term_group(&p.group.bytes[p.tag.len()..])
            .map_err(|e| internal(format!("a new group does not decode: {}", e.0)))?;
        insert_group(conn, p.kind, &h, &p.group.bytes)?;
    }
    let m = p.member();
    insert_member(
        conn,
        m,
        &MemberRow {
            kind: p.kind,
            display_name: p.name.clone(),
            source: p.source.clone(),
            first_order: false,
        },
    )?;
    for r in term_refs(&p.group.members[0], h) {
        if r != m {
            insert_dep(conn, m, r)?;
        }
    }
    Ok(())
}

/// Points `p.name` at its new member and clears its todo entry. `None` when the name already
/// pointed there with the same source.
pub(crate) fn bind_prop(
    conn: &Connection,
    p: &PreparedProp,
    cause: &str,
) -> DbResult<Option<Moved>> {
    let new = p.member();
    let old = get_name(conn, p.kind, &p.name)?;
    clear_todo(conn, p.kind, &p.name)?;
    if old == Some(new) && name_source(conn, p.kind, &p.name)?.as_deref() == Some(p.source.as_str())
    {
        return Ok(None);
    }
    set_name(conn, p.kind, &p.name, Some((new, &p.source)), cause)?;
    Ok(Some(Moved {
        kind: p.kind,
        name: p.name.clone(),
        old,
        new,
    }))
}

/// The rows of the spec for `target`, `(row name, member)`, sorted by name.
pub(crate) fn spec_rows(conn: &Connection, target: &str) -> DbResult<Vec<(String, MemberRef)>> {
    Ok(names(conn, Kind::Spec)?
        .into_iter()
        .filter(|(n, _)| spec_target(n) == target)
        .collect())
}

/// The stored form bound to a spec row or law.
pub(crate) fn stored_prop_form(conn: &Connection, kind: Kind, name: &str) -> DbResult<Form> {
    let src = name_source(conn, kind, name)?
        .ok_or_else(|| internal(format!("`{name}` has no source")))?;
    let forms = parse_forms(&src)
        .map_err(|ds| internal(format!("stored source does not parse: {ds:?}")))?;
    forms
        .into_iter()
        .next()
        .ok_or_else(|| internal("empty stored source"))
}

/// The spec for `target` as one form with all of its properties (in name order), or `None`.
pub(crate) fn spec_form(conn: &Connection, target: &str) -> DbResult<Option<SpecDecl>> {
    let mut merged: Option<SpecDecl> = None;
    for (row, _) in spec_rows(conn, target)? {
        let Form::Spec(s) = stored_prop_form(conn, Kind::Spec, &row)? else {
            return Err(internal(format!("spec row `{row}` holds no spec")));
        };
        match &mut merged {
            None => merged = Some(s),
            Some(m) => {
                if m.ty != s.ty {
                    return Err(internal(format!(
                        "the rows of `{target}`'s spec disagree on its type"
                    )));
                }
                m.props.extend(s.props)
            }
        }
    }
    Ok(merged)
}

/// The spec for `target` as `view` shows it, with names shortened against `scope`, or `None`.
pub(crate) fn spec_display(
    conn: &Connection,
    scope: &Scope,
    target: &str,
) -> DbResult<Option<String>> {
    Ok(spec_form(conn, target)?.map(|s| display_source(scope, target, &Form::Spec(s))))
}

/// Rejects spec and law forms whose names are taken, in the codebase or earlier in the batch.
pub(crate) fn check_prop_names(conn: &Connection, forms: &[Form], code: &[TopLevel]) -> Res<()> {
    let mut errs = Vec::new();
    let mut seen: Vec<(Kind, &str)> = Vec::new();
    let batch_rows: Vec<String> = forms
        .iter()
        .filter_map(|f| match f {
            Form::Spec(s) => Some(s),
            _ => None,
        })
        .flat_map(|s| s.props.iter().map(|p| prop_name(&s.name, &p.name)))
        .collect();
    let batch_targets: Vec<&str> = forms
        .iter()
        .filter_map(|f| match f {
            Form::Spec(s) => Some(s.name.as_str()),
            _ => None,
        })
        .collect();
    let batch_laws: Vec<&str> = forms
        .iter()
        .filter_map(|f| match f {
            Form::Law(_) | Form::Refines(_) => Some(f.name()),
            _ => None,
        })
        .collect();
    let builtins = Env::new().builtins;
    for f in forms {
        let (kind, name) = match f {
            Form::Spec(s) => (Kind::Spec, s.name.as_str()),
            Form::Law(_) | Form::Refines(_) => (Kind::Law, f.name()),
            Form::Top(_) => continue,
        };
        let path = AstPath::root(name);
        if name.contains('#') {
            errs.push(
                Diagnostic::new(
                    "store.invalid_name",
                    format!("`{name}` may not contain `#`"),
                )
                .at_path(&path)
                .hint("`#` is reserved for old versions, which are shown as `Name#hash`"),
            );
            continue;
        }
        if let Form::Spec(s) = f
            && let Some(p) = s.props.iter().find(|p| p.name.contains('#'))
        {
            errs.push(
                Diagnostic::new(
                    "store.invalid_name",
                    format!("`{}` may not contain `#`", p.name),
                )
                .at_path(&path)
                .hint("`#` is reserved for old versions, which are shown as `Name#hash`"),
            );
            continue;
        }
        if kind == Kind::Spec && builtins.contains_key(name) {
            errs.push(
                Diagnostic::new(
                    "store.invalid_name",
                    format!("`{name}` is a built-in function"),
                )
                .at_path(&path)
                .hint("built-ins cannot be redefined, so no definition could implement this spec"),
            );
            continue;
        }
        if kind == Kind::Law
            && (get_name(conn, Kind::Term, name)
                .map_err(|d| vec![d])?
                .is_some()
                || code
                    .iter()
                    .any(|f| matches!(f, TopLevel::Def(_)) && f.name() == name))
        {
            errs.push(
                Diagnostic::new(
                    "store.name_exists",
                    format!("a definition named `{name}` exists"),
                )
                .at_path(&path)
                .hint("choose another name for the law"),
            );
            continue;
        }
        if kind == Kind::Spec
            && (get_name(conn, Kind::Law, name)
                .map_err(|d| vec![d])?
                .is_some()
                || batch_laws.contains(&name))
        {
            errs.push(
                Diagnostic::new("store.name_exists", format!("a law named `{name}` exists"))
                    .at_path(&path)
                    .hint("a law has that name, so no definition could implement this spec"),
            );
            continue;
        }
        if kind == Kind::Law
            && (!spec_rows(conn, name).map_err(|d| vec![d])?.is_empty()
                || batch_targets.contains(&name))
        {
            errs.push(
                Diagnostic::new("store.name_exists", format!("`{name}` has a spec"))
                    .at_path(&path)
                    .hint(
                        "a law with that name would keep any definition from implementing the spec",
                    ),
            );
            continue;
        }
        let clash = match f {
            Form::Law(_) | Form::Refines(_) => (get_name(conn, Kind::Spec, name)
                .map_err(|d| vec![d])?
                .is_some()
                || batch_rows.iter().any(|r| r == name))
            .then(|| format!("a spec property named `{name}` exists")),
            Form::Spec(s) => {
                let mut found = None;
                for p in &s.props {
                    let row = prop_name(&s.name, &p.name);
                    if get_name(conn, Kind::Law, &row)
                        .map_err(|d| vec![d])?
                        .is_some()
                        || batch_laws.contains(&row.as_str())
                    {
                        found = Some(format!("a law named `{row}` exists"));
                        break;
                    }
                }
                found
            }
            Form::Top(_) => None,
        };
        if let Some(what) = clash {
            errs.push(
                Diagnostic::new("store.name_exists", what)
                    .at_path(&path)
                    .hint("law names and spec property names (`target/prop`) must differ"),
            );
            continue;
        }
        let taken = match kind {
            Kind::Spec => !spec_rows(conn, name).map_err(|d| vec![d])?.is_empty(),
            _ => get_name(conn, kind, name).map_err(|d| vec![d])?.is_some(),
        };
        if taken || seen.contains(&(kind, name)) {
            let what = if kind == Kind::Spec {
                format!("`{name}` already has a spec")
            } else {
                format!("the law `{name}` is already defined")
            };
            errs.push(
                Diagnostic::new("store.name_exists", what)
                    .at_path(&path)
                    .hint("use update to replace it"),
            );
        }
        seen.push((kind, name));
    }
    if errs.is_empty() { Ok(()) } else { Err(errs) }
}

/// Rejects property names in an updated spec that could not be bound: a `#`, or a row name a law
/// already has. (A law being updated already exists under its name.)
pub(crate) fn check_updated_rows(conn: &Connection, form: &Form) -> Res<()> {
    let Form::Spec(s) = form else {
        return Ok(());
    };
    let path = AstPath::root(s.name.clone());
    let mut errs = Vec::new();
    for p in &s.props {
        let row = prop_name(&s.name, &p.name);
        if p.name.contains('#') {
            errs.push(
                Diagnostic::new(
                    "store.invalid_name",
                    format!("`{}` may not contain `#`", p.name),
                )
                .at_path(&path)
                .hint("`#` is reserved for old versions, which are shown as `Name#hash`"),
            );
        } else if get_name(conn, Kind::Law, &row)
            .map_err(|d| vec![d])?
            .is_some()
        {
            errs.push(
                Diagnostic::new("store.name_exists", format!("a law named `{row}` exists"))
                    .at_path(&path)
                    .hint("law names and spec property names (`target/prop`) must differ"),
            );
        }
    }
    if errs.is_empty() { Ok(()) } else { Err(errs) }
}

/// A property: one property of a spec, or a law.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PropInfo {
    pub kind: Kind,
    /// `target/prop` or the law's name.
    pub name: String,
    pub member: MemberRef,
    /// The specified definition, for a spec's property.
    pub target: Option<String>,
}

/// What a property is checked against.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Implementation {
    /// A law: nothing.
    Law,
    /// The specified definition does not exist yet.
    Missing,
    /// It exists, but its type is not as general as the spec's.
    Mismatch {
        member: MemberRef,
        expected: String,
        actual: String,
    },
    Term(MemberRef),
}

/// Whether a definition of type `scheme` can be used at every instance of the spec type `spec`:
/// `spec`'s type and row variables are rigid, its holes (arrows without `!`) constrain nothing,
/// and `scheme` is instantiated to match it (as `find` does).
pub(crate) fn conforms(env: &Env, scheme: &Scheme, spec: &SType) -> bool {
    let Ok(want) = annotation(env, spec, &AstPath::root("spec"), Holes::Quantify) else {
        return false;
    };
    let mut tvs = Tvs::new();
    let skolems: Vec<Ty> = want
        .scheme
        .vars
        .iter()
        .map(|v| tvs.fresh_skolem(&v.name))
        .collect();
    let rows: Vec<Ty> = want
        .rows
        .iter()
        .map(|r| match r {
            Some(n) => tvs.fresh_row_skolem(n),
            None => tvs.fresh_row(1),
        })
        .collect();
    let want = subst_scheme(&want.scheme.ty, &skolems, &rows);
    let (have, _) = tvs.instantiate(scheme, 1);
    tvs.unify(env, &have, &want).is_ok()
}

fn implementation_in(conn: &Connection, view: &View, p: &PropInfo) -> DbResult<Implementation> {
    let Some(target) = &p.target else {
        return Ok(Implementation::Law);
    };
    let Some(m) = get_name(conn, Kind::Term, target)? else {
        return Ok(Implementation::Missing);
    };
    let spec = spec_form(conn, target)?
        .ok_or_else(|| internal(format!("`{target}` has a property but no spec")))?;
    let scheme = view
        .env
        .globals
        .get(target)
        .ok_or_else(|| internal(format!("`{target}` is not in the view")))?;
    Ok(if conforms(&view.env, scheme, &spec.ty) {
        Implementation::Term(m)
    } else {
        Implementation::Mismatch {
            member: m,
            expected: type_text(&spec.ty),
            actual: type_text(&scheme.to_surface()),
        }
    })
}

impl Codebase {
    /// Every current property: spec properties, then laws, each sorted by name.
    pub fn props(&self) -> Result<Vec<PropInfo>, Diagnostic> {
        let mut out = Vec::new();
        for kind in [Kind::Spec, Kind::Law] {
            for (name, member) in names(&self.conn, kind)? {
                let target = (kind == Kind::Spec).then(|| spec_target(&name).to_string());
                out.push(PropInfo {
                    kind,
                    name,
                    member,
                    target,
                });
            }
        }
        Ok(out)
    }

    pub fn implementation(&self, p: &PropInfo) -> Result<Implementation, Diagnostic> {
        let view = load_view(&self.conn, &[])?;
        implementation_in(&self.conn, &view, p)
    }

    /// What each of `props` is checked against, in order, loading the view once and resolving
    /// each spec's implementation once (every property of a spec shares it).
    pub fn implementations(&self, props: &[PropInfo]) -> Result<Vec<Implementation>, Diagnostic> {
        let view = load_view(&self.conn, &[])?;
        let mut known: HashMap<&str, Implementation> = HashMap::new();
        props
            .iter()
            .map(|p| match &p.target {
                None => Ok(Implementation::Law),
                Some(t) => {
                    if let Some(imp) = known.get(t.as_str()) {
                        return Ok(imp.clone());
                    }
                    let imp = implementation_in(&self.conn, &view, p)?;
                    known.insert(t, imp.clone());
                    Ok(imp)
                }
            })
            .collect()
    }

    /// The spec for `target` as one form, as `view` shows it (a `(namespace …)` header and
    /// short names), or `None` if it has none.
    pub fn spec_source(&self, target: &str) -> Result<Option<String>, Diagnostic> {
        let scope = Scope::from_env(&load_view(&self.conn, &[])?.env);
        spec_display(&self.conn, &scope, target)
    }

    pub fn check_record(
        &self,
        prop: MemberRef,
        implementation: Option<MemberRef>,
    ) -> Result<Option<CheckRecord>, Diagnostic> {
        get_check(&self.conn, prop, implementation)
    }

    pub fn record_check(&mut self, r: &CheckRecord) -> Result<(), Diagnostic> {
        put_check(&self.conn, r)
    }

    /// Whether `name` has a stored (not derived) todo entry: its member is stale.
    pub fn in_stored_todo(&self, kind: Kind, name: &str) -> Result<bool, Diagnostic> {
        in_todo(&self.conn, kind, name)
    }

    /// The JSON-encoded inputs remembered for `prop`, oldest first.
    pub fn counterexamples(&self, prop: MemberRef) -> Result<Vec<String>, Diagnostic> {
        counterexamples(&self.conn, prop)
    }

    pub fn remember_counterexample(
        &mut self,
        prop: MemberRef,
        args: &str,
    ) -> Result<(), Diagnostic> {
        add_counterexample(&self.conn, prop, args)
    }

    /// The todo entries that checks imply: a spec with no definition, a definition whose type
    /// does not conform to its spec, and a definition or law with a failing property. They are
    /// computed from the current members and the cached results, so they are never stale.
    /// A name that already has a stored todo entry is skipped: its member is stale, and the
    /// stored entry explains it.
    pub(crate) fn check_todos(&self) -> Result<Vec<TodoItem>, Diagnostic> {
        let view = load_view(&self.conn, &[])?;
        let mut out = Vec::new();
        let mut failing: BTreeMap<(Kind, String), Vec<String>> = BTreeMap::new();
        let mut known: HashMap<String, Implementation> = HashMap::new();
        for p in self.props()? {
            let (owner, implementation) = match &p.target {
                None => {
                    if in_todo(&self.conn, Kind::Law, &p.name)? {
                        continue;
                    }
                    ((Kind::Law, p.name.clone()), None)
                }
                Some(t) => {
                    if in_todo(&self.conn, Kind::Term, t)?
                        || in_todo(&self.conn, Kind::Spec, &p.name)?
                    {
                        continue;
                    }
                    let first = !known.contains_key(t);
                    if first {
                        known.insert(t.clone(), implementation_in(&self.conn, &view, &p)?);
                    }
                    match &known[t] {
                        Implementation::Missing => {
                            if first {
                                out.push(TodoItem {
                                    kind: Kind::Spec,
                                    name: t.clone(),
                                    reason: format!(
                                        "spec.unimplemented: `{t}` has a spec but no definition"
                                    ),
                                });
                            }
                            continue;
                        }
                        Implementation::Mismatch {
                            expected, actual, ..
                        } => {
                            if first {
                                out.push(TodoItem {
                                    kind: Kind::Term,
                                    name: t.clone(),
                                    reason: format!(
                                        "spec.type_mismatch: its spec wants {expected}, but it has type {actual}"
                                    ),
                                });
                            }
                            continue;
                        }
                        Implementation::Term(m) => ((Kind::Term, t.clone()), Some(*m)),
                        Implementation::Law => continue,
                    }
                }
            };
            if let Some(r) = get_check(&self.conn, p.member, implementation)?
                && (r.status == "failed" || r.status == "budget_exceeded")
            {
                failing.entry(owner).or_default().push(p.name.clone());
            }
        }
        for ((kind, name), props) in failing {
            out.push(TodoItem {
                kind,
                name,
                reason: format!("spec.failed: {}", props.join(", ")),
            });
        }
        Ok(out)
    }
}
