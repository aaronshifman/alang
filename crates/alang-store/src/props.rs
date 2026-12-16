//! Specs' properties and laws. Each property is checked as a standalone expression, hashed as a
//! one-member definition group, and bound in its own namespace: `Kind::Spec` rows are named
//! `target/prop`, `Kind::Law` rows by the law's name. A spec's property takes the implementation
//! under test as its first parameter, so its hash never depends on the implementation.

use std::cell::OnceCell;
use std::collections::{BTreeMap, HashMap, HashSet};

use alang_syntax::{
    AstPath, ConformsDecl, Diagnostic, EffLabel, EffRow, EffectLawDecl, Expr, Form, LawDecl,
    PropDecl, RefinesDecl, RequiresDecl, SpecDecl, TopLevel, Type as SType, parse_forms, prop_name,
};
use alang_types::{
    CheckedDef, Core, Env, Holes, Labels, Position, Scheme, Tvs, Ty, VarKind, annotation,
    annotation_scheme, check_expr_at, check_program, elaborate_refines, generatable, holds_mutable,
    ints, property_effects, property_params, subst_gen, subst_scheme, type_text, var_kinds,
};
use rusqlite::Connection;

use crate::codebase::{Codebase, Item, Moved, TodoItem};
use crate::convert::Ctx;
use crate::db::*;
use crate::decode::decode_term_group;
use crate::group::{HashedGroup, hash_term_group};
use crate::hash::Hash;
use crate::hir::HDef;
use crate::laws::{
    CONFORMS_TAG, EFFECT_LAW_TAG, conformance_rows, effect_law_rows, laws_of, pending_conformances,
};
use crate::refs::{effect_member, term_effect_refs, term_refs};
use crate::requires::{
    REQUIRES_TAG, RequiresShape, calls_subject_on_inputs, checked_name, guard, requires_def,
    requires_rows, requires_shape,
};
use crate::resolve::{Scope, display_source, with_std_hints};
use crate::view::{View, def_scheme, labels, load_term_group, load_view, member_name};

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
    /// The effect rule's `spec.effectful_property` refusal. Only a lenient import keeps a
    /// property that has one (and stores it with a todo entry).
    pub effectful: Option<Diagnostic>,
    /// What running it does (`property_effects`, without an implementation).
    pub effects: Labels,
    /// Where its diagnostics point: the body.
    pub path: AstPath,
    /// A spec's requires row (V6): no implementation parameter, so its type is shown whole.
    pub requires: bool,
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
            type_text: shown_prop_type(self.kind, self.requires, &self.checked.scheme),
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
        Kind::Spec => bytes
            .strip_prefix(SPEC_TAG)
            .or_else(|| bytes.strip_prefix(REQUIRES_TAG)),
        Kind::Law => bytes
            .strip_prefix(LAW_TAG)
            .or_else(|| bytes.strip_prefix(REFINES_TAG))
            .or_else(|| bytes.strip_prefix(EFFECT_LAW_TAG))
            .or_else(|| bytes.strip_prefix(CONFORMS_TAG)),
        _ => None,
    }
}

/// How a property's type is shown: a spec's property without its first parameter (the
/// implementation under test, which the user never writes). A requires row has no such
/// parameter and is shown whole.
pub(crate) fn shown_prop_type(kind: Kind, requires: bool, scheme: &Scheme) -> String {
    let ty = match (&scheme.ty, kind) {
        (Ty::Fun(_, _, rest), Kind::Spec) if !requires => (**rest).clone(),
        (t, _) => t.clone(),
    };
    type_text(
        &Scheme {
            vars: scheme.vars.clone(),
            rows: scheme.rows,
            task_rows: scheme.task_rows.clone(),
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
/// spec's properties use the implementation at. `rows` names the variables used as rows: a bare
/// one given to a data type's row parameter (`e` in `(Resp e)`, H10) is the empty row, as a
/// row's tail is.
fn int_instance(ty: &SType, rows: &HashSet<String>) -> SType {
    let go = |t: &SType| int_instance(t, rows);
    match ty {
        SType::Forall(_, b) => go(b),
        SType::Var(v) if rows.contains(v) => SType::Row(EffRow {
            labels: vec![],
            tail: None,
        }),
        SType::Var(_) => SType::Con("Int".into(), vec![]),
        SType::Con(n, args) => SType::Con(n.clone(), args.iter().map(go).collect()),
        SType::Fun(args, r) => SType::Fun(args.iter().map(go).collect(), Box::new(go(r))),
        // A spec's row variables are tested at the empty row, as its type variables at `Int`.
        SType::Eff(r, b) => SType::Eff(int_row(r, rows), Box::new(go(b))),
        // V7: a row argument, tested like any row.
        SType::Row(r) => SType::Row(int_row(r, rows)),
    }
}

/// `r` at the empty tail, with its user labels' arguments at their `Int` instance.
fn int_row(r: &EffRow, rows: &HashSet<String>) -> EffRow {
    let labels = r.labels.iter().map(|l| match l {
        EffLabel::User(n, args) => EffLabel::User(
            n.clone(),
            args.iter().map(|a| int_instance(a, rows)).collect(),
        ),
        b => b.clone(),
    });
    EffRow {
        labels: labels.collect(),
        tail: None,
    }
}

/// `(fn (TARGET) (let ((TARGET (the T' TARGET))) BODY))`: the property, with the implementation
/// under test as its first parameter.
pub(crate) fn with_self(env: &Env, target: &str, ty: &SType, body: &Expr) -> Expr {
    let rows: HashSet<String> = var_kinds(env, ty)
        .into_iter()
        .filter(|(_, k)| *k == VarKind::Row)
        .map(|(v, _)| v)
        .collect();
    Expr::Fn(
        vec![target.to_string()],
        Box::new(Expr::Let(
            vec![(
                target.to_string(),
                Expr::The(
                    Box::new(int_instance(ty, &rows)),
                    Box::new(Expr::Var(target.to_string())),
                ),
            )],
            Box::new(body.clone()),
        )),
    )
}

/// The expression a stored property form is checked as, and the root its check is at: a law's
/// (or an effect law's) body, a `refines` law's elaboration, or a spec's (single) property
/// wrapped by `with_self`, or a conformance's elaboration from its effect's stored law.
pub(crate) fn property_expr(conn: &Connection, env: &Env, form: &Form) -> Res<(Expr, String)> {
    match form {
        Form::Law(l) => Ok((l.body.clone(), format!("{}/body", l.name))),
        Form::Refines(r) => Ok((elaborate_refines(env, r)?.expr, r.name.clone())),
        Form::Spec(s) if s.props.len() == 1 => {
            let p = &s.props[0];
            let root = format!("{}/body", prop_name(&s.name, &p.name));
            Ok((with_self(env, &s.name, &s.ty, &p.body), root))
        }
        Form::EffectLaw(d) => Ok((
            d.law.body.clone(),
            alang_types::law_root(&d.effect, &d.law.name).to_string(),
        )),
        Form::Conforms(c) => {
            let [d] = conformed_laws(conn, c)?
                .try_into()
                .map_err(|_| vec![internal("a stored conformance names no law")])?;
            let name = prop_name(&c.handler, &d.law.name);
            let conformed = elaborate_conformance(env, c, &d)?;
            Ok((conformed.expr, body_root(&name)))
        }
        _ => Err(vec![internal("not a stored property's form")]),
    }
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
/// With `lenient` (import), a property the effect rule refuses is still prepared, with the
/// refusal in `effectful`.
pub(crate) fn prepare_props(
    conn: &Connection,
    view: &View,
    form: &Form,
    lenient: bool,
) -> Res<Vec<PreparedProp>> {
    let ps = match form {
        // One pipeline for specs, shared with propagation (`prepare_spec_rows`).
        Form::Spec(s) => {
            let mut out = Vec::new();
            let mut errs = Vec::new();
            for (_, row) in prepare_spec_rows(conn, view, s)? {
                match row {
                    Row::Ok(p) => out.push(*p),
                    Row::Failed(ds) => errs.extend(ds),
                    // Its requires row's own errors are reported.
                    Row::Blocked(..) => {}
                }
            }
            if !errs.is_empty() {
                return Err(errs);
            }
            out
        }
        _ => {
            let mut ps = prepare_all(conn, view, form)?;
            let mut state = StateIndex::new(conn);
            for p in &mut ps {
                refuse_shared_state(conn, &mut state, p).map_err(|d| vec![d])?;
            }
            ps
        }
    };
    let refused: Vec<Diagnostic> = ps.iter().filter_map(|p| p.effectful.clone()).collect();
    if lenient || refused.is_empty() {
        Ok(ps)
    } else {
        Err(refused)
    }
}

/// Sets `p.effectful` when `p` reaches a top-level definition's state (spec §5).
fn refuse_shared_state(
    conn: &Connection,
    state: &mut StateIndex,
    p: &mut PreparedProp,
) -> DbResult<()> {
    if p.effectful.is_none() && touches_state(p.effects) {
        let mut refs = term_refs(&p.group.members[0], p.group.hash);
        refs.remove(&p.member());
        if let Some(holder) = state.holder(refs)? {
            let caf = member_name(conn, Kind::Term, holder)?;
            p.effectful = Some(shared_state_refusal(
                &p.name, None, false, p.effects, &caf, &p.path,
            ));
        }
    }
    Ok(())
}

/// The spec rows no hint may suggest while `s` is prepared (A2): every current requires row and
/// every row `s` defines.
fn hidden_rows(conn: &Connection, s: &SpecDecl) -> DbResult<HashSet<String>> {
    let mut out = requires_rows(conn)?;
    out.extend(row_names(s).map(|r| prop_name(&s.name, r)));
    Ok(out)
}

/// One row of a spec, prepared on its own (`prepare_spec`).
pub(crate) enum Row {
    Ok(Box<PreparedProp>),
    /// The row's own errors.
    Failed(Vec<Diagnostic>),
    /// A guarded property (A3) whose spec has a requires row that failed: the name of that
    /// row and its errors.
    Blocked(String, Vec<Diagnostic>),
}

/// Each row of spec `s`, prepared against `view`, as `(row name, outcome)`: requires rows first
/// (their members guard the properties, A3), then properties. A property that meets the
/// calling convention (A4) is hashed with the guard of every requires row, in name order.
fn prepare_spec(conn: &Connection, view: &View, s: &SpecDecl) -> Vec<(String, Row)> {
    let models = Models::new(conn);
    let mut out = Vec::new();
    let mut reqs: Vec<(String, MemberRef, usize)> = Vec::new();
    let mut failed: Option<(String, Vec<Diagnostic>)> = None;
    for r in &s.requires {
        let name = prop_name(&s.name, &r.name);
        match prepare_requires(conn, view, s, r) {
            Ok(pp) => {
                reqs.push((name.clone(), pp.member(), pp.checked.scheme.vars.len()));
                out.push((name, Row::Ok(Box::new(pp))));
            }
            Err(ds) => {
                if failed.is_none() {
                    failed = Some((name.clone(), ds.clone()));
                }
                out.push((name, Row::Failed(ds)));
            }
        }
    }
    reqs.sort_by(|a, b| a.0.cmp(&b.0));
    let reqs: Vec<(MemberRef, usize)> = reqs.into_iter().map(|(_, m, v)| (m, v)).collect();
    let arity = requires_shape(&s.ty).map_or(0, |sh| sh.arity);
    for p in &s.props {
        let name = prop_name(&s.name, &p.name);
        let row = match prepare_spec_prop(view, &models, s, p) {
            Err(ds) => Row::Failed(ds),
            Ok(pp) if s.requires.is_empty() => Row::Ok(Box::new(pp)),
            Ok(pp) if !calls_subject_on_inputs(&pp.group.members[0], arity) => {
                Row::Ok(Box::new(pp))
            }
            Ok(mut pp) => match (&failed, pp.group.members.pop()) {
                (Some((r, ds)), _) => Row::Blocked(r.clone(), ds.clone()),
                (None, Some(def)) => {
                    pp.group = hash_def(guard(def, &reqs, arity), pp.tag);
                    Row::Ok(Box::new(pp))
                }
                (None, None) => Row::Failed(vec![internal("a property group has no member")]),
            },
        };
        out.push((name, row));
    }
    out
}

/// Each row of the spec `s`, checked, validated and hashed on its own (`prepare_spec`), with
/// the shared-state refusal in each prepared row's `effectful`: what `prepare_props` and
/// `propagate` (A3) both prepare a spec with. `Err` when the spec's type itself is ill-formed.
pub(crate) fn prepare_spec_rows(
    conn: &Connection,
    view: &View,
    s: &SpecDecl,
) -> Res<Vec<(String, Row)>> {
    annotation_scheme(&view.env, &s.ty, &AstPath::root(s.name.clone()).ty())
        .map_err(|d| vec![d])?;
    let mut state = StateIndex::new(conn);
    let mut rows = prepare_spec(conn, view, s);
    for (_, row) in &mut rows {
        if let Row::Ok(p) = row {
            refuse_shared_state(conn, &mut state, p).map_err(|d| vec![d])?;
        }
    }
    Ok(rows)
}

/// Prepares a law (a spec goes through `prepare_spec_rows`). A conformance reads its effect's
/// laws from their rows in `conn`.
fn prepare_all(conn: &Connection, view: &View, form: &Form) -> Res<Vec<PreparedProp>> {
    let models = Models::new(conn);
    match form {
        Form::Law(l) => Ok(vec![prepare_law(view, &models, l)?]),
        Form::Refines(r) => Ok(vec![prepare_refines(view, &models, r)?]),
        Form::EffectLaw(d) => Ok(vec![prepare_effect_law(view, d)?]),
        Form::Conforms(c) => {
            let mut out = Vec::new();
            let mut errs = Vec::new();
            for d in conformed_laws(conn, c)? {
                match prepare_conformance(view, &models, c, &d) {
                    Ok(p) => out.push(p),
                    Err(ds) => errs.extend(ds),
                }
            }
            if errs.is_empty() { Ok(out) } else { Err(errs) }
        }
        Form::Spec(_) | Form::Top(_) | Form::AssumeTotal(_) => Err(vec![internal(
            "prepare_all takes a law, not a spec, code or an assumption",
        )]),
    }
}

/// Where a law's or spec property's diagnostics point (named `target/prop` or by the law):
/// its body. Define time and the derived `Effectful` verdict share it.
fn body_root(name: &str) -> String {
    format!("{name}/body")
}

fn prepare_law(view: &View, models: &Models, l: &LawDecl) -> Res<PreparedProp> {
    let root = body_root(&l.name);
    let checked =
        check_expr_at(&view.env, &l.body, &root).map_err(|ds| with_std_hints(&view.env, ds))?;
    finish(
        view,
        models,
        Kind::Law,
        &l.name,
        Form::Law(l.clone()),
        checked,
        &root,
        prop_tag(Kind::Law),
    )
}

/// An effect law (V8 §2): checked by `check_effect_law`, which already refuses every effect but
/// the law's own, so it skips `finish`'s effect rule. It is never run on its own: the
/// conformance rows elaborated from it are, with its inputs generated, so an input that can't be
/// generated is refused here, early.
fn prepare_effect_law(view: &View, d: &EffectLawDecl) -> Res<PreparedProp> {
    let name = prop_name(&d.effect, &d.law.name);
    let path = alang_types::law_root(&d.effect, &d.law.name);
    let checked = alang_types::check_effect_law(&view.env, &d.effect, &d.law.name, &d.law.body)
        .map_err(|ds| with_std_hints(&view.env, ds))?;
    let ints = vec![Ty::int(); checked.scheme.vars.len()];
    let params = property_params(&subst_gen(&checked.scheme.ty, &ints), false)
        .ok_or_else(|| vec![internal("a checked effect law is not a property")])?;
    refuse_ungeneratable(
        view,
        &name,
        &params,
        &path,
        "a law's inputs are generated for each handler that conforms to it; build functions and references inside the law instead",
    )?;
    let group = hash_prop(view, &name, &checked, EFFECT_LAW_TAG)?;
    Ok(PreparedProp {
        kind: Kind::Law,
        name,
        source: Form::EffectLaw(d.clone()).to_sexpr().to_string(),
        group,
        checked,
        tag: EFFECT_LAW_TAG,
        mapped: None,
        effectful: None,
        effects: Labels::EMPTY,
        path,
        requires: false,
    })
}

/// `check.ungeneratable` at `path` unless every one of `name`'s parameters `params` can be
/// generated, all together, exactly as the checker will generate them. `hint` is the way
/// forward, unless the type is opaque without generate-via, which names its own (A3).
fn refuse_ungeneratable(
    view: &View,
    name: &str,
    params: &[Ty],
    path: &AstPath,
    hint: &str,
) -> Res<()> {
    let Err((i, why)) = generatable(&view.env, params) else {
        return Ok(());
    };
    let hint = alang_types::no_generate_via_hint(&view.env, &why).unwrap_or_else(|| hint.into());
    Err(vec![
        Diagnostic::new(
            "check.ungeneratable",
            format!("parameter {} of `{name}` cannot be generated: {why}", i + 1),
        )
        .at_path(path)
        .hint(hint),
    ])
}

/// The laws of `c.effect` that `c` covers, from their rows: every one, or the one it names.
/// `c.effect` must be a current effect with laws.
pub(crate) fn conformed_laws(conn: &Connection, c: &ConformsDecl) -> Res<Vec<EffectLawDecl>> {
    let (handler, effect) = (&c.handler, &c.effect);
    if get_name(conn, Kind::Effect, effect)
        .map_err(|d| vec![d])?
        .is_none()
    {
        return Err(vec![
            Diagnostic::new(
                "resolve.unknown_type",
                format!("`{effect}` is not an effect"),
            )
            .at_path(&AstPath::root(handler.as_str()))
            .hint("a handler conforms to the laws of an effect: (conforms HANDLER EFFECT)"),
        ]);
    }
    let laws: Vec<EffectLawDecl> = laws_of(conn, effect)
        .map_err(|d| vec![d])?
        .into_iter()
        .map(|(_, _, d)| d)
        .collect();
    if laws.is_empty() {
        return Err(vec![
            Diagnostic::new(
                "conforms.no_laws",
                format!("`{effect}` has no laws for `{handler}` to conform to"),
            )
            .at_path(&AstPath::root(handler.as_str()))
            .hint(format!("add (law NAME (fn …)) rows to `{effect}`")),
        ]);
    }
    let Some(law) = &c.law else {
        return Ok(laws);
    };
    if let Some(d) = laws.iter().find(|d| &d.law.name == law) {
        return Ok(vec![d.clone()]);
    }
    let known: Vec<String> = laws.iter().map(|d| format!("`{}`", d.law.name)).collect();
    Err(vec![
        Diagnostic::new(
            "conforms.unknown_law",
            format!("`{effect}` has no law `{law}`"),
        )
        .at_path(&AstPath::root(prop_name(handler, law)))
        .hint(format!(
            "`{effect}`'s laws are {}; leave the law out to conform to all of them",
            known.join(", ")
        )),
    ])
}

/// `alang_types::elaborate_conformance` of `c.handler` to the stored law `d`, its diagnostics
/// told as a law's are: at the row's body `H/L/body`, but for `conforms.*` ones (about the
/// row as a whole, at `H/L`).
fn elaborate_conformance(
    env: &Env,
    c: &ConformsDecl,
    d: &EffectLawDecl,
) -> Res<alang_types::Conformed> {
    alang_types::elaborate_conformance(env, &c.handler, &c.effect, &d.law.name, &d.law.body)
        .map_err(|ds| {
            let row = prop_name(&c.handler, &d.law.name);
            let (own, other): (Vec<Diagnostic>, Vec<Diagnostic>) = with_std_hints(env, ds)
                .into_iter()
                .partition(|d| d.code.starts_with("conforms."));
            own.into_iter()
                .chain(reroot(other, &row, &body_root(&row)))
                .collect()
        })
}

/// The conformance row `H/L` of handler `c.handler` to the stored law `d` of `c.effect`: an
/// ordinary law once elaborated, so `finish` applies the effect rule to it.
fn prepare_conformance(
    view: &View,
    models: &Models,
    c: &ConformsDecl,
    d: &EffectLawDecl,
) -> Res<PreparedProp> {
    let conformed = elaborate_conformance(&view.env, c, d)?;
    let name = prop_name(&c.handler, &d.law.name);
    let form = Form::Conforms(ConformsDecl {
        handler: c.handler.clone(),
        effect: c.effect.clone(),
        law: Some(d.law.name.clone()),
    });
    finish(
        view,
        models,
        Kind::Law,
        &name,
        form,
        conformed.checked,
        &body_root(&name),
        CONFORMS_TAG,
    )
}

fn prepare_refines(view: &View, models: &Models, r: &RefinesDecl) -> Res<PreparedProp> {
    let refined = elaborate_refines(&view.env, r).map_err(|ds| with_std_hints(&view.env, ds))?;
    let mut p = finish(
        view,
        models,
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

fn prepare_spec_prop(
    view: &View,
    models: &Models,
    s: &SpecDecl,
    p: &PropDecl,
) -> Res<PreparedProp> {
    let name = prop_name(&s.name, &p.name);
    let root = body_root(&name);
    let wrapped = with_self(&view.env, &s.name, &s.ty, &p.body);
    let checked = check_expr_at(&view.env, &wrapped, &root).map_err(|ds| {
        let ds = reroot(
            with_std_hints(&view.env, ds),
            &format!("{root}/fn-body/bind[0]/ann"),
            &format!("{}/type", s.name),
        );
        reroot(ds, &format!("{root}/fn-body/let-body"), &root)
    })?;
    let single = Form::Spec(SpecDecl {
        name: s.name.clone(),
        ty: s.ty.clone(),
        requires: vec![],
        props: vec![p.clone()],
    });
    finish(
        view,
        models,
        Kind::Spec,
        &name,
        single,
        checked,
        &root,
        prop_tag(Kind::Spec),
    )
}

#[allow(clippy::too_many_arguments)]
fn finish(
    view: &View,
    models: &Models,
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
        let shown = shown_prop_type(kind, false, &checked.scheme);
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
    refuse_ungeneratable(
        view,
        name,
        &params,
        &path,
        "properties take generated inputs; build functions and references inside the property instead",
    )?;
    let (effects, user) = property_effects(&view.env, &checked.scheme, checked.effects, None);
    let user: Vec<String> = user.into_iter().map(|u| u.name).collect();
    let site = RuleSite {
        name,
        implementation: None,
        path: &path,
    };
    let effectful = effect_rule(&view.env, &site, effects, &user, models, &params)
        .err()
        .map(|d| {
            if d.code == "spec.effectful_property"
                && effects.contains(Labels::IO)
                && calls_builtin(&checked.body, "random-seed")
            {
                d.hint(SEED_HINT)
            } else {
                d
            }
        });
    let group = hash_prop(view, name, &checked, tag)?;
    Ok(PreparedProp {
        kind,
        name: name.to_string(),
        source: form.to_sexpr().to_string(),
        group,
        checked,
        tag,
        mapped: None,
        effectful,
        effects,
        path,
        requires: false,
    })
}

/// A checked property (or requires row) converted and hashed as a one-member group whose bytes
/// start with `tag`.
fn hash_prop(
    view: &View,
    name: &str,
    checked: &CheckedDef,
    tag: &'static [u8],
) -> Res<HashedGroup<HDef>> {
    let none = HashMap::new();
    let ctx = Ctx {
        data_local: &[],
        term_local: &[],
        data: &none,
        terms: &none,
        effects: &HashMap::new(),
        mentioned: &Default::default(),
        external: view,
    };
    let def = ctx
        .def(checked)
        .map_err(|e| vec![internal(format!("cannot convert `{name}`: {e:?}"))])?;
    Ok(hash_def(def, tag))
}

/// `def` hashed as a one-member group whose bytes start with `tag`.
fn hash_def(def: HDef, tag: &'static [u8]) -> HashedGroup<HDef> {
    let (group, _) = hash_term_group(vec![def]);
    let mut bytes = tag.to_vec();
    bytes.extend_from_slice(&group.bytes);
    HashedGroup {
        hash: Hash::of(&bytes),
        members: group.members,
        bytes,
    }
}

/// A `spec.bad_requires` diagnostic (A2) at the row's body.
fn bad_requires(message: String, root: &str) -> Diagnostic {
    Diagnostic::new("spec.bad_requires", message)
        .at_path(&AstPath::root(root.to_string()))
        .hint("write it as (fn (x ...) BOOL-EXPR) over the spec's inputs, pure and total")
}

/// Whether a type diagnostic is about effects: the row of a requires row is closed (`[]`).
fn is_effect_diagnostic(d: &Diagnostic) -> bool {
    matches!(
        d.code.as_str(),
        "type.effect_mismatch" | "type.unhandled_effect" | "type.recursive_effect"
    )
}

/// Whether `path` (under the row's body `root`) is the row's result: its function's body, or a
/// tail position of it (a branch, a `let`'s body, a match arm's right-hand side).
fn is_result_path(path: &str, root: &str) -> bool {
    let Some(rest) = path.strip_prefix(&format!("{root}/fn-body")) else {
        return false;
    };
    rest.split('/')
        .filter(|s| !s.is_empty())
        .all(|s| matches!(s, "then" | "else" | "let-body" | "rhs") || s.starts_with("arm["))
}

/// A diagnostic from checking `checked` (the definition a requires row is checked as), told
/// about the row: paths under `checked` move to the row (`target/RNAME/…`) or, for its type, to
/// the spec's type, and a hint naming the unwritable definition or a spec row in `hidden` is
/// dropped (rows are never callable); any other suggestion is kept.
fn about_row(
    mut d: Diagnostic,
    checked: &str,
    row: &str,
    target: &str,
    hidden: &HashSet<String>,
) -> Diagnostic {
    if let Some(p) = &d.path {
        let ty = format!("{checked}/type");
        d.path = Some(if let Some(rest) = p.strip_prefix(&ty) {
            format!("{target}/type{rest}")
        } else if let Some(rest) = p.strip_prefix(checked) {
            format!("{row}{rest}")
        } else {
            p.clone()
        });
    }
    d.message = d.message.replace(checked, row);
    if d.hint.as_deref().is_some_and(|h| {
        h.contains(checked) || hidden.iter().any(|r| h.contains(&format!("`{r}`")))
    }) {
        d.hint = None;
        d.repair = None;
    }
    d
}

/// Checks and hashes one requires row of `s` (A1, A2): its body checked at `ANN`
/// (`requires_def`), with no implementation parameter, tagged `REQUIRES_TAG`.
fn prepare_requires(
    conn: &Connection,
    view: &View,
    s: &SpecDecl,
    r: &RequiresDecl,
) -> Res<PreparedProp> {
    let name = prop_name(&s.name, &r.name);
    let root = body_root(&name);
    let row = &r.name;
    let target = &s.name;
    let Some(RequiresShape { arity, ann }) = requires_shape(&s.ty) else {
        return Err(vec![bad_requires(
            format!(
                "the requires row `{row}` of `{target}` takes inputs, but `{target}` is not a \
                 function (its type is {})",
                type_text(&s.ty)
            ),
            &root,
        )]);
    };
    if arity == 0 {
        return Err(vec![
            bad_requires(
                format!("a requires row needs a spec with inputs; `{target}` takes none"),
                &root,
            )
            .hint("remove the requires row; a spec with no inputs has nothing to filter"),
        ]);
    }
    match &r.body {
        Expr::Fn(params, _) if params.len() == arity => {}
        Expr::Fn(params, _) => {
            return Err(vec![bad_requires(
                format!(
                    "the requires row `{row}` of `{target}` takes {} inputs, but `{target}` \
                     takes {arity}",
                    params.len()
                ),
                &root,
            )]);
        }
        _ => {
            return Err(vec![bad_requires(
                format!(
                    "the requires row `{row}` of `{target}` must be a function (fn (x ...) COND) \
                     of `{target}`'s {arity} inputs"
                ),
                &root,
            )]);
        }
    }
    let checked_as = checked_name(&name);
    let def = TopLevel::Def(requires_def(&name, ann, &r.body));
    let mut checked = check_program(&view.env, &[def]).map_err(|ds| {
        // Only an error's hints need the rows no hint may suggest.
        let hidden = match hidden_rows(conn, s) {
            Ok(h) => h,
            Err(d) => return vec![d],
        };
        with_std_hints(&view.env, ds)
            .into_iter()
            .map(|d| {
                let d = about_row(d, &checked_as, &name, target, &hidden);
                if !d.code.starts_with("type.") {
                    return d;
                }
                let at = d.path.clone().unwrap_or_else(|| root.clone());
                let (message, hint) = if is_effect_diagnostic(&d) {
                    (format!("must be pure and total: {}", d.message), None)
                } else if d.code == "type.mismatch" && is_result_path(&at, &root) {
                    (format!("must return Bool: {}", d.message), None)
                } else {
                    (
                        format!("is ill-typed: {} (at {at})", d.message),
                        d.hint.clone(),
                    )
                };
                let mut out = bad_requires(
                    format!("the requires row `{row}` of `{target}` {message}"),
                    &root,
                );
                if hint.is_some() {
                    out.hint = hint;
                }
                out.expected = d.expected.clone();
                out.actual = d.actual.clone();
                out
            })
            .collect::<Vec<_>>()
    })?;
    // One definition in, one checked definition out.
    let checked = checked
        .defs
        .pop()
        .ok_or_else(|| vec![internal("checking a requires row gave no definition")])?;
    let path = AstPath::root(root.clone());
    let single = Form::Spec(SpecDecl {
        name: s.name.clone(),
        ty: s.ty.clone(),
        requires: vec![r.clone()],
        props: vec![],
    });
    let group = hash_prop(view, &name, &checked, REQUIRES_TAG)?;
    Ok(PreparedProp {
        kind: Kind::Spec,
        name,
        source: single.to_sexpr().to_string(),
        group,
        checked,
        tag: REQUIRES_TAG,
        mapped: None,
        effectful: None,
        effects: Labels::EMPTY,
        path,
        requires: true,
    })
}

/// The hint of a property refused for io that reads `random-seed` (B1, A11).
const SEED_HINT: &str = "a property can't read entropy: take the seed as a generated argument, \
     (fn (seed …) …), and pass it to std.random's random-from-seed";

/// Whether `c` mentions the builtin `name` anywhere. A mention need not run (it may sit in a
/// lambda never called), so callers pair this with the effects that say it can.
fn calls_builtin(c: &Core, name: &str) -> bool {
    let any = |cs: &[Core]| cs.iter().any(|c| calls_builtin(c, name));
    match c {
        Core::Builtin { name: n, .. } => n == name,
        Core::Lit(_)
        | Core::Local { .. }
        | Core::Global { .. }
        | Core::Op { .. }
        | Core::Hole { .. } => false,
        Core::Ctor { args, .. } => any(args),
        Core::App(a, b) => calls_builtin(a, name) || calls_builtin(b, name),
        Core::Lam { body, .. } | Core::Quote(body) | Core::Splice(body) => {
            calls_builtin(body, name)
        }
        Core::Let { value, body, .. } => calls_builtin(value, name) || calls_builtin(body, name),
        Core::LetRec { binds, body } => {
            binds.iter().any(|b| calls_builtin(&b.value, name)) || calls_builtin(body, name)
        }
        Core::If(a, b, c) => {
            calls_builtin(a, name) || calls_builtin(b, name) || calls_builtin(c, name)
        }
        Core::Match { scrut, arms, .. } => {
            calls_builtin(scrut, name) || arms.iter().any(|a| calls_builtin(&a.body, name))
        }
        Core::Handle {
            body, clauses, ret, ..
        } => {
            calls_builtin(body, name)
                || any(clauses)
                || ret.as_ref().is_some_and(|r| calls_builtin(r, name))
        }
    }
}

/// Whether a property with effects `labels` can reach state: only then can it share a
/// top-level definition's.
fn touches_state(labels: Labels) -> bool {
    labels.contains(Labels::ST) || labels.contains(Labels::ASYNC)
}

/// A top-level definition whose evaluation has `st` or `async` holds state (a `Ref`, `Array`,
/// `Mutex` or `Chan`, or a closure over one) made once per run, when it is first used, and seen
/// by every trial that reaches it (spec §5's non-local `st`). Such a definition is a non-value
/// that allocates, or refers to one.
///
/// `StateIndex` answers, for a member, which holder it reaches through stored term
/// dependencies. Each member's labels and dependencies are loaded once, and answers are
/// memoized per strongly connected component, so one index serves every property of a call.
pub(crate) struct StateIndex<'c> {
    conn: &'c Connection,
    nodes: HashMap<MemberRef, StateNode>,
    groups: HashMap<Hash, Vec<HDef>>,
    /// The holder each finished member reaches, if any.
    reach: HashMap<MemberRef, Option<MemberRef>>,
}

struct StateNode {
    stateful: bool,
    deps: Vec<MemberRef>,
}

impl<'c> StateIndex<'c> {
    pub(crate) fn new(conn: &'c Connection) -> Self {
        StateIndex {
            conn,
            nodes: HashMap::new(),
            groups: HashMap::new(),
            reach: HashMap::new(),
        }
    }

    fn load(&mut self, m: MemberRef) -> DbResult<()> {
        if self.nodes.contains_key(&m) {
            return Ok(());
        }
        let node = if member(self.conn, m)?.is_some_and(|r| r.kind == Kind::Term) {
            if let std::collections::hash_map::Entry::Vacant(e) = self.groups.entry(m.hash) {
                e.insert(load_term_group(self.conn, m.hash)?);
            }
            let def = self.groups[&m.hash]
                .get(m.idx as usize)
                .ok_or_else(|| internal(format!("member {}/{} is missing", m.hash, m.idx)))?;
            StateNode {
                stateful: touches_state(labels(&def.effects)?),
                deps: dependencies(self.conn, m)?,
            }
        } else {
            StateNode {
                stateful: false,
                deps: Vec::new(),
            }
        };
        self.nodes.insert(m, node);
        Ok(())
    }

    /// The first holder reachable from `starts` (themselves included).
    pub(crate) fn holder(
        &mut self,
        starts: impl IntoIterator<Item = MemberRef>,
    ) -> DbResult<Option<MemberRef>> {
        for m in starts {
            if let Some(h) = self.reach_from(m)? {
                return Ok(Some(h));
            }
        }
        Ok(None)
    }

    /// The holder `root` reaches: the one a dependency reaches if any (the definition that
    /// really holds the state, not an alias of it), else `root`'s component's own. Tarjan's
    /// algorithm, iterative, so long dependency chains cannot overflow the stack; components
    /// finish dependencies first.
    fn reach_from(&mut self, root: MemberRef) -> DbResult<Option<MemberRef>> {
        if let Some(r) = self.reach.get(&root) {
            return Ok(*r);
        }
        let mut index: HashMap<MemberRef, (usize, usize)> = HashMap::new();
        let mut stack: Vec<MemberRef> = Vec::new();
        let mut on_stack: HashSet<MemberRef> = HashSet::new();
        let mut calls: Vec<(MemberRef, usize)> = Vec::new();
        self.load(root)?;
        index.insert(root, (0, 0));
        stack.push(root);
        on_stack.insert(root);
        calls.push((root, 0));
        while let Some(&(v, i)) = calls.last() {
            if let Some(&w) = self.nodes[&v].deps.get(i) {
                calls.last_mut().expect("nonempty").1 += 1;
                if w == v || self.reach.contains_key(&w) {
                    continue;
                }
                if let Some(&(wi, _)) = index.get(&w) {
                    if on_stack.contains(&w) {
                        let e = index.get_mut(&v).expect("indexed");
                        e.1 = e.1.min(wi);
                    }
                    continue;
                }
                self.load(w)?;
                let n = index.len();
                index.insert(w, (n, n));
                stack.push(w);
                on_stack.insert(w);
                calls.push((w, 0));
                continue;
            }
            calls.pop();
            let (vi, vl) = index[&v];
            if let Some(&(u, _)) = calls.last() {
                let e = index.get_mut(&u).expect("indexed");
                e.1 = e.1.min(vl);
            }
            if vl != vi {
                continue;
            }
            let at = stack.iter().rposition(|m| *m == v).expect("on the stack");
            let comp: Vec<MemberRef> = stack.split_off(at);
            for m in &comp {
                on_stack.remove(m);
            }
            let outside = comp
                .iter()
                .flat_map(|m| self.nodes[m].deps.iter())
                .filter(|d| !comp.contains(d))
                .find_map(|d| self.reach.get(d).copied().flatten());
            let own = comp.iter().copied().find(|m| self.nodes[m].stateful);
            let r = outside.or(own);
            for m in comp {
                self.reach.insert(m, r);
            }
        }
        Ok(self.reach[&root])
    }
}

/// `spec.effectful_property` for a property with effects `labels` that reaches the state of
/// the top-level definition `caf` (through `implementation`, if given; `own` when `caf` is the
/// implementation itself).
fn shared_state_refusal(
    name: &str,
    implementation: Option<&str>,
    own: bool,
    labels: Labels,
    caf: &str,
    path: &AstPath,
) -> Diagnostic {
    let through = implementation.map_or(String::new(), |i| format!(", run against `{i}`,"));
    let hint = if own {
        format!(
            "move the `(ref …)` inside `{caf}`'s `fn`, so that every call makes its own; \
             every trial must start fresh"
        )
    } else {
        format!(
            "every trial must start fresh: build the Ref (or Mutex or Chan) inside the property, \
             or pass it in as an argument instead of reaching `{caf}`"
        )
    };
    Diagnostic::new(
        "spec.effectful_property",
        format!(
            "`{name}`{through} has effects {labels}: it reaches state held by `{caf}`, a \
             top-level definition evaluated once per run"
        ),
    )
    .at_path(path)
    .hint(hint)
}

/// The model handler of each effect (V8 §4), read from the store once, and only when a hint
/// first asks for it.
pub(crate) struct Models<'a> {
    conn: &'a Connection,
    map: OnceCell<HashMap<String, String>>,
}

impl<'a> Models<'a> {
    pub(crate) fn new(conn: &'a Connection) -> Models<'a> {
        Models {
            conn,
            map: OnceCell::new(),
        }
    }

    /// The model handler of `effect`, if it has one. A store error reads as none: the map only
    /// shapes a hint, which never fails its caller.
    fn of(&self, effect: &str) -> Option<&str> {
        let map = self
            .map
            .get_or_init(|| model_handlers(self.conn).unwrap_or_default());
        map.get(effect).map(String::as_str)
    }
}

/// Each effect with a model handler (V8 §4): a handler declared with `conforms` to it, which
/// here means none of its conformance rows for the effect is pending or waits in todo
/// (effectful or stale), so its rows are pure and current. The first such handler in name
/// order. Check results are not consulted (a row whose check fails still counts), and neither
/// is how much the handler conforms to: a single-law `(conforms H E L)` counts as well.
fn model_handlers(conn: &Connection) -> DbResult<HashMap<String, String>> {
    let rows = conformance_rows(conn)?;
    let mut waiting: HashSet<(String, String)> = pending_conformances(conn)?
        .into_iter()
        .map(|(row, e)| (spec_target(&row).to_string(), e))
        .collect();
    for (n, _, c) in &rows {
        if in_todo(conn, Kind::Law, n)? {
            waiting.insert((c.handler.clone(), c.effect.clone()));
        }
    }
    let mut pairs: Vec<(String, String)> = rows
        .into_iter()
        .map(|(_, _, c)| (c.handler, c.effect))
        .filter(|p| !waiting.contains(p))
        .collect();
    pairs.sort();
    let mut out = HashMap::new();
    for (h, e) in pairs {
        out.entry(e).or_insert(h);
    }
    Ok(out)
}

/// Which property the effect rule judges, and where its diagnostic points.
#[derive(Clone, Copy)]
pub(crate) struct RuleSite<'a> {
    pub name: &'a str,
    /// A spec's implementation, when its rows are part of the labels judged.
    pub implementation: Option<&'a str>,
    pub path: &'a AstPath,
}

/// `spec.effectful_property` unless running a property with effects `labels` and generated
/// inputs `params` is safe during checks (spec §5): no `io`, and `st` only when no input can
/// hold a `Ref` or `Array`. `implementation` names a spec's implementation when its rows are
/// included in `labels` (the property alone passed the rule when it was defined). A property
/// that performs user effects (`user`, their names) is `type.unhandled_effect` (H8); its hint
/// has a clause per effect, naming its model handler (`models`) when it has one.
pub(crate) fn effect_rule(
    env: &Env,
    site: &RuleSite,
    labels: Labels,
    user: &[String],
    models: &Models,
    params: &[Ty],
) -> Result<(), Diagnostic> {
    let RuleSite {
        name,
        implementation,
        path,
    } = *site;
    if !user.is_empty() {
        let hint = user
            .iter()
            .map(|e| match models.of(e) {
                Some(h) => format!(
                    "run it under `{h}`, a model handler that conforms to `{e}`: ({h} (fn () …))"
                ),
                None => format!("handle `{e}` inside the property with (handle …)"),
            })
            .collect::<Vec<_>>()
            .join("; ");
        return Err(Diagnostic::new(
            "type.unhandled_effect",
            format!(
                "the property `{name}` performs {}, which nothing handles",
                user.join(", ")
            ),
        )
        .at_path(path)
        .hint(hint));
    }
    let io = labels.contains(Labels::IO);
    let why = if io {
        "a property may not do IO"
    } else if labels.contains(Labels::ST) && params.iter().any(|p| holds_mutable(env, p)) {
        "its state reaches a generated input, which can hold a Ref or Array"
    } else {
        return Ok(());
    };
    let message = match implementation {
        None => format!("`{name}` has effects {labels}: {why}"),
        Some(imp) => format!("`{name}`, run against `{imp}`, has effects {labels}: {why}"),
    };
    let hint = match (io, implementation) {
        (true, None) => "properties run many times during checks, so they must be repeatable: \
             keep IO out of the property and test the pure function behind it (split the \
             computation from the printing or reading)"
            .to_string(),
        (true, Some(imp)) => format!(
            "split `{imp}` into a pure core that the spec describes and a caller that does the \
             IO, or drop the property"
        ),
        (false, _) => "don't mutate a generated input: copy it into a fresh Array inside the \
             property (or the implementation), or take an immutable type"
            .to_string(),
    };
    // Every label at once almost always comes from calling a function taken out of a data field.
    let hint = if labels == Labels::ALL {
        format!(
            "a data field's function type written without ! has every effect: write (! [] T) on \
             the field if it holds pure functions; otherwise, {hint}"
        )
    } else {
        hint
    };
    Err(Diagnostic::new("spec.effectful_property", message)
        .at_path(path)
        .hint(hint))
}

/// What an effectful property's todo adds when the property is locked: only a human can
/// change it, so the fix is elsewhere.
pub(crate) fn locked_note(conn: &Connection, kind: Kind, name: &str) -> DbResult<&'static str> {
    Ok(if crate::locks::get_lock(conn, kind, name)?.is_some() {
        "; it is locked: revert the change that brought the effect in, or a human must unlock it"
    } else {
        ""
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
    // A property that performs or handles an effect depends on it (H13), as code does.
    let def = &p.group.members[0];
    let effects = term_effect_refs(def, h).into_iter().map(effect_member);
    for r in term_refs(def, h).into_iter().chain(effects) {
        if r != m {
            insert_dep(conn, m, r)?;
        }
    }
    // Whether it reaches a definition with holes (TH1): it holds none itself.
    let deps: Vec<MemberRef> = term_refs(def, h).into_iter().collect();
    crate::holes::record_group(conn, [(m, 0, deps.as_slice())])?;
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
    if p.kind == Kind::Law {
        // A pending conformance row (V8) is pending no more.
        crate::laws::clear_pending(conn, &p.name)?;
    }
    // A property can't hold holes (`parse.misplaced_hole`), but it can use a definition that
    // does: it waits for the fill too (TH1).
    crate::holes::mark(conn, p.kind, &p.name, new, || {
        format!("`{}` has holes", p.name)
    })?;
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
        old_type: None,
        new_type: None,
    }))
}

/// The names of every row of `s` (requires rows, then properties), without the target.
pub(crate) fn row_names(s: &SpecDecl) -> impl Iterator<Item = &str> {
    s.requires
        .iter()
        .map(|r| r.name.as_str())
        .chain(s.props.iter().map(|p| p.name.as_str()))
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
    let forms = parse_forms(&src).map_err(|ds| unparsable(kind, name, &ds))?;
    forms
        .into_iter()
        .next()
        .ok_or_else(|| internal("empty stored source"))
}

/// The spec for `target` as one form with all of its rows (each kind in name order), or `None`.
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
                m.requires.extend(s.requires);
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

/// The operations of the stored effects and of the effects in `code`, by full name.
fn op_names(conn: &Connection, code: &[TopLevel]) -> DbResult<Vec<String>> {
    let mut out = Vec::new();
    for (n, _) in crate::db::names(conn, Kind::Effect)? {
        if let TopLevel::Effect(e) = crate::codebase::stored_form(conn, Kind::Effect, &n)? {
            out.extend(e.ops.into_iter().map(|o| o.name));
        }
    }
    for f in code {
        if let TopLevel::Effect(e) = f {
            out.extend(e.ops.iter().map(|o| o.name.clone()));
        }
    }
    Ok(out)
}

/// The rows `(conforms H E [L])` makes in a batch of `forms`: one per law of E, stored or added
/// by an `effect-law` form of the batch (bound before conformances are prepared), or only L's.
/// An unknown effect or law makes none; preparing reports it.
fn conformance_row_names(
    conn: &Connection,
    c: &ConformsDecl,
    forms: &[Form],
) -> DbResult<Vec<String>> {
    let mut laws: Vec<String> = laws_of(conn, &c.effect)?
        .into_iter()
        .map(|(_, _, d)| d.law.name)
        .collect();
    laws.extend(forms.iter().filter_map(|f| match f {
        Form::EffectLaw(d) if d.effect == c.effect => Some(d.law.name.clone()),
        _ => None,
    }));
    laws.sort();
    laws.dedup();
    laws.retain(|l| c.law.as_ref().is_none_or(|w| w == l));
    Ok(laws.iter().map(|l| prop_name(&c.handler, l)).collect())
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
        .flat_map(|s| row_names(s).map(|p| prop_name(&s.name, p)))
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
    // The rows the batch's conformances make, which its laws may not take.
    let mut batch_conformances: Vec<String> = Vec::new();
    for f in forms {
        if let Form::Conforms(c) = f {
            batch_conformances.extend(conformance_row_names(conn, c, forms).map_err(|d| vec![d])?);
        }
    }
    // Operations share the term namespace with definitions, and so with laws (H4).
    let ops = if batch_laws.is_empty() {
        Vec::new()
    } else {
        op_names(conn, code).map_err(|d| vec![d])?
    };
    let builtins = Env::new().builtins;
    let mut effect_laws: Vec<String> = Vec::new();
    // The conformance rows of the batch so far, with their effects.
    let mut conformances: Vec<(String, String)> = Vec::new();
    for f in forms {
        let (kind, name) = match f {
            Form::Spec(s) => (Kind::Spec, s.name.as_str()),
            Form::Law(_) | Form::Refines(_) => (Kind::Law, f.name()),
            Form::Top(_) | Form::AssumeTotal(_) => continue,
            // Its row `E/L`: the parser refuses two laws of one effect with one name, so only a
            // stored row (or an `effect-law` form beside the effect) can take it.
            Form::EffectLaw(d) => {
                let row = prop_name(&d.effect, &d.law.name);
                let mut taken = effect_laws.contains(&row);
                for k in [Kind::Law, Kind::Spec, Kind::Term] {
                    taken |= get_name(conn, k, &row).map_err(|d| vec![d])?.is_some();
                }
                if taken {
                    errs.push(
                        Diagnostic::new(
                            "store.name_exists",
                            format!("`{row}` is already defined"),
                        )
                        .at_path(&AstPath::root(row.as_str()))
                        .hint("update the effect to replace its laws (on the command line: alang update NAME FILE)"),
                    );
                }
                effect_laws.push(row);
                continue;
            }
            Form::Conforms(c) => {
                for row in conformance_row_names(conn, c, forms).map_err(|d| vec![d])? {
                    let taken_by = if batch_rows.contains(&row) {
                        Some("a spec property")
                    } else if batch_laws.contains(&row.as_str()) {
                        Some("a law")
                    } else {
                        None
                    };
                    let clash = match taken_by {
                        Some(what) => Some(
                            Diagnostic::new(
                                "store.name_exists",
                                format!("{what} named `{row}` exists"),
                            )
                            .at_path(&AstPath::root(row.as_str()))
                            .hint("law names, spec property names (`target/prop`) and conformance rows (`HANDLER/LAW`) must differ"),
                        ),
                        None => conformance_clash(conn, c, &row, &conformances)
                            .map_err(|d| vec![d])?,
                    };
                    errs.extend(clash);
                    conformances.push((row, c.effect.clone()));
                }
                continue;
            }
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
            && let Some(p) = row_names(s).find(|p| p.contains('#'))
        {
            errs.push(
                Diagnostic::new("store.invalid_name", format!("`{p}` may not contain `#`"))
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
        if kind == Kind::Law && ops.iter().any(|o| o == name) {
            errs.push(
                Diagnostic::new(
                    "store.name_exists",
                    format!("an effect operation named `{name}` exists"),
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
        if kind == Kind::Law && batch_conformances.iter().any(|r| r == name) {
            errs.push(
                Diagnostic::new(
                    "store.name_exists",
                    format!("a conformance of the batch makes a law named `{name}`"),
                )
                .at_path(&path)
                .hint("law names and conformance rows (`HANDLER/LAW`) must differ: choose another name for the law"),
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
                for p in row_names(s) {
                    let row = prop_name(&s.name, p);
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
            // Checked above.
            Form::Top(_) | Form::AssumeTotal(_) | Form::EffectLaw(_) | Form::Conforms(_) => None,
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
                    .hint("use update to replace it (on the command line: alang update NAME FILE)"),
            );
        }
        seen.push((kind, name));
    }
    if errs.is_empty() { Ok(()) } else { Err(errs) }
}

/// `conforms.law_clash` when the row `row` of `c` is a conformance of its handler to another
/// effect with a law of the same name (in the codebase, or in `seen`: the batch's rows so far,
/// with their effects); `store.name_exists` when it is taken otherwise.
pub(crate) fn conformance_clash(
    conn: &Connection,
    c: &ConformsDecl,
    row: &str,
    seen: &[(String, String)],
) -> DbResult<Option<Diagnostic>> {
    let path = AstPath::root(row);
    if seen.iter().any(|(r, e)| r == row && *e == c.effect) {
        return Ok(Some(
            Diagnostic::new(
                "store.name_exists",
                format!(
                    "`{}` conforms to `{}` twice in the batch (the row `{row}`)",
                    c.handler, c.effect
                ),
            )
            .at_path(&path)
            .hint("remove one of the (conforms …) forms"),
        ));
    }
    // `Some(effect)` for a conformance (pending ones included), `None` for another law.
    let pending = pending_conformances(conn)?
        .into_iter()
        .find(|(r, _)| r == row)
        .map(|(_, e)| e);
    let bound = match seen.iter().find(|(r, _)| r == row) {
        Some((_, e)) => Some(Some(e.clone())),
        None if pending.as_ref().is_some_and(|e| *e != c.effect) => Some(pending),
        None if get_name(conn, Kind::Law, row)?.is_some() => {
            match stored_prop_form(conn, Kind::Law, row)? {
                Form::Conforms(o) => Some(Some(o.effect)),
                _ => Some(None),
            }
        }
        None => None,
    };
    Ok(match bound {
        Some(Some(e)) if e != c.effect => Some(
            Diagnostic::new(
                "conforms.law_clash",
                format!(
                    "`{}` conforms to `{e}` and `{}`, which both have a law `{}`",
                    c.handler,
                    c.effect,
                    prop_part(row)
                ),
            )
            .at_path(&path)
            .hint("rename one of the laws"),
        ),
        Some(_) => Some(
            Diagnostic::new(
                "store.name_exists",
                format!("the law `{row}` is already defined"),
            )
            .at_path(&path)
            .hint("use update to replace it (on the command line: alang update NAME FILE)"),
        ),
        None if get_name(conn, Kind::Spec, row)?.is_some() => Some(
            Diagnostic::new(
                "store.name_exists",
                format!("a spec property named `{row}` exists"),
            )
            .at_path(&path)
            .hint("law names and spec property names (`target/prop`) must differ"),
        ),
        None => None,
    })
}

/// Rejects property names in an updated spec that could not be bound: a `#`, or a row name a law
/// already has. (A law being updated already exists under its name.)
pub(crate) fn check_updated_rows(conn: &Connection, form: &Form) -> Res<()> {
    let Form::Spec(s) = form else {
        return Ok(());
    };
    let path = AstPath::root(s.name.clone());
    let mut errs = Vec::new();
    for p in row_names(s) {
        let row = prop_name(&s.name, p);
        if p.contains('#') {
            errs.push(
                Diagnostic::new("store.invalid_name", format!("`{p}` may not contain `#`"))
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
    /// It conforms, but brings effects the property may not have (spec §5): running it would
    /// do IO, or reach a generated input's state. `reason` is `spec.effectful_property: …`.
    Effectful {
        member: MemberRef,
        reason: String,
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
    let base = target_implementation(conn, view, target)?;
    with_effects(
        conn,
        view,
        &mut StateIndex::new(conn),
        &Models::new(conn),
        p,
        base,
    )
}

/// What the properties of `target`'s spec are checked against, before the effect rule (which
/// depends on each property): `Missing`, `Mismatch` or `Term`.
fn target_implementation(conn: &Connection, view: &View, target: &str) -> DbResult<Implementation> {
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

/// `base`, or `Effectful` when `base` is a conforming implementation whose rows, flowing into
/// spec property `p` through its first parameter, break the effect rule (plan A12).
fn with_effects(
    conn: &Connection,
    view: &View,
    state: &mut StateIndex,
    models: &Models,
    p: &PropInfo,
    base: Implementation,
) -> DbResult<Implementation> {
    let (Implementation::Term(m), Some(target)) = (&base, &p.target) else {
        return Ok(base);
    };
    let scheme = view
        .env
        .globals
        .get(target)
        .ok_or_else(|| internal(format!("`{target}` is not in the view")))?;
    let group = load_term_group(conn, p.member.hash)?;
    let def = group
        .get(p.member.idx as usize)
        .ok_or_else(|| internal(format!("`{}` has no member", p.name)))?;
    // A property whose types left the view is stale; its stored todo entry blocks it.
    let Ok(prop) = def_scheme(def, p.member.hash, view.ty_names()) else {
        return Ok(base);
    };
    // Running the property evaluates the implementation first (a CAF's body runs on first
    // use), so its evaluation labels count too: they are `env.effects`, loaded from its member.
    let imp_eval = view
        .env
        .effects
        .get(target)
        .copied()
        .unwrap_or(Labels::EMPTY);
    let eval = labels(&def.effects)?.union(imp_eval);
    let (effects, user) = property_effects(&view.env, &prop, eval, Some(scheme));
    let user: Vec<String> = user.into_iter().map(|u| u.name).collect();
    let params = property_params(&ints(&prop.ty), true).unwrap_or_default();
    let path = AstPath::root(body_root(&p.name));
    let site = RuleSite {
        name: &p.name,
        implementation: Some(target),
        path: &path,
    };
    let mut verdict = effect_rule(&view.env, &site, effects, &user, models, &params);
    if verdict.is_ok() && touches_state(effects) {
        let mut starts = term_refs(def, p.member.hash);
        starts.remove(&p.member);
        starts.insert(*m);
        if let Some(holder) = state.holder(starts)? {
            let caf = member_name(conn, Kind::Term, holder)?;
            verdict = Err(shared_state_refusal(
                &p.name,
                Some(target),
                holder == *m,
                effects,
                &caf,
                &path,
            ));
        }
    }
    Ok(match verdict {
        Ok(()) => base,
        Err(d) => Implementation::Effectful {
            member: *m,
            reason: format!(
                "{}: {} (at {}); {}",
                d.code,
                d.message,
                d.path.unwrap_or_default(),
                d.hint.unwrap_or_default()
            ),
        },
    })
}

impl Codebase {
    /// Every current property: spec properties, then laws, each sorted by name. A spec's
    /// requires rows are not properties (see `requires`), nor are effect laws (V8): only the
    /// conformance rows elaborated from them run.
    pub fn props(&self) -> Result<Vec<PropInfo>, Diagnostic> {
        self.props_without(&requires_rows(&self.conn)?, &effect_law_rows(&self.conn)?)
    }

    /// `props`, given the requires rows (`requires_rows`) and effect-law rows
    /// (`effect_law_rows`) to leave out.
    fn props_without(
        &self,
        reqs: &HashSet<String>,
        effect_laws: &HashSet<String>,
    ) -> Result<Vec<PropInfo>, Diagnostic> {
        let mut out = Vec::new();
        for kind in [Kind::Spec, Kind::Law] {
            for (name, member) in names(&self.conn, kind)? {
                let hidden = match kind {
                    Kind::Spec => reqs,
                    _ => effect_laws,
                };
                if hidden.contains(&name) {
                    continue;
                }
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

    /// What the law row `name` conforms (V8 §3): `(conforms H E L)`, or `None` when `name` is
    /// not a current conformance row.
    pub fn conformance(&self, name: &str) -> Result<Option<ConformsDecl>, Diagnostic> {
        if get_name(&self.conn, Kind::Law, name)?.is_none() {
            return Ok(None);
        }
        Ok(match stored_prop_form(&self.conn, Kind::Law, name)? {
            Form::Conforms(c) => Some(c),
            _ => None,
        })
    }

    /// Every current conformance row, `(name, form)`, in name order: one query.
    pub fn conformances(&self) -> Result<Vec<(String, ConformsDecl)>, Diagnostic> {
        Ok(conformance_rows(&self.conn)?
            .into_iter()
            .map(|(n, _, c)| (n, c))
            .collect())
    }

    /// The law rows (`E/L`) of effect `effect`, in name order.
    pub fn effect_laws(&self, effect: &str) -> Result<Vec<String>, Diagnostic> {
        Ok(laws_of(&self.conn, effect)?
            .into_iter()
            .map(|(n, _, _)| n)
            .collect())
    }

    /// The names (`E/L`) of every current effect-law row, of every effect: one query, for
    /// listings.
    pub fn effect_law_names(&self) -> Result<HashSet<String>, Diagnostic> {
        effect_law_rows(&self.conn)
    }

    /// The current requires rows of `target`'s spec (V6), in name order.
    pub fn requires(&self, target: &str) -> Result<Vec<PropInfo>, Diagnostic> {
        Ok(self.spec_rows(target)?.0)
    }

    /// The names (`target/RNAME`) of every current requires row, of every spec: one query, for
    /// listings (V6 A16).
    pub fn requires_names(&self) -> Result<HashSet<String>, Diagnostic> {
        requires_rows(&self.conn)
    }

    /// The current properties of `target`'s spec (its rows other than requires rows), in name
    /// order.
    pub fn spec_props(&self, target: &str) -> Result<Vec<PropInfo>, Diagnostic> {
        Ok(self.spec_rows(target)?.1)
    }

    /// Whether the stored group `hash` is a requires row's (V6 A1): what a guarded property's
    /// guard calls (`alang_store::is_guard_condition`).
    pub fn is_requires_group(&self, hash: &Hash) -> Result<bool, Diagnostic> {
        crate::requires::is_requires_group(&self.conn, hash)
    }

    /// Every current row of `target`'s spec, split into its requires rows and its properties,
    /// each in name order.
    pub fn spec_rows(&self, target: &str) -> Result<(Vec<PropInfo>, Vec<PropInfo>), Diagnostic> {
        let reqs = requires_rows(&self.conn)?;
        Ok(spec_rows(&self.conn, target)?
            .into_iter()
            .map(|(name, member)| PropInfo {
                kind: Kind::Spec,
                name,
                member,
                target: Some(target.to_string()),
            })
            .partition(|p| reqs.contains(&p.name)))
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
        let mut state = StateIndex::new(&self.conn);
        let models = Models::new(&self.conn);
        props
            .iter()
            .map(|p| match &p.target {
                None => Ok(Implementation::Law),
                Some(t) => {
                    let base = match known.get(t.as_str()) {
                        Some(imp) => imp.clone(),
                        None => {
                            let imp = target_implementation(&self.conn, &view, t)?;
                            known.insert(t, imp.clone());
                            imp
                        }
                    };
                    with_effects(&self.conn, &view, &mut state, &models, p, base)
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
    /// does not conform to its spec or that brings effects one of its properties may not have,
    /// and a definition or law with a failing property. They are computed from the current
    /// members and the cached results, so they are never stale.
    /// A name that already has a stored todo entry is skipped: its member is stale, and the
    /// stored entry explains it.
    pub(crate) fn check_todos(&self) -> Result<Vec<TodoItem>, Diagnostic> {
        let view = load_view(&self.conn, &[])?;
        let reqs = requires_rows(&self.conn)?;
        let props = self.props_without(&reqs, &effect_law_rows(&self.conn)?)?;
        let mut out = Vec::new();
        let mut failing: BTreeMap<(Kind, String), Vec<String>> = BTreeMap::new();
        let mut known: HashMap<String, Implementation> = HashMap::new();
        let mut effectful: HashSet<String> = HashSet::new();
        let mut state = StateIndex::new(&self.conn);
        let models = Models::new(&self.conn);
        for p in &props {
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
                        let imp = target_implementation(&self.conn, &view, t)?;
                        out.extend(target_todo(t, &imp));
                        known.insert(t.clone(), imp);
                    }
                    match with_effects(&self.conn, &view, &mut state, &models, p, known[t].clone())?
                    {
                        // Reported once, above.
                        Implementation::Missing | Implementation::Mismatch { .. } => continue,
                        // One entry per definition, naming the first such property.
                        Implementation::Effectful { reason, .. } => {
                            if effectful.insert(t.clone()) {
                                let locked = locked_note(&self.conn, Kind::Spec, &p.name)?;
                                out.push(TodoItem {
                                    kind: Kind::Term,
                                    name: t.clone(),
                                    reason: format!("{reason}{locked}"),
                                    holes: Vec::new(),
                                    fix: None,
                                });
                            }
                            continue;
                        }
                        Implementation::Term(m) => ((Kind::Term, t.clone()), Some(m)),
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
        // A spec with only requires rows has no property above, but its definition can still be
        // missing or mismatched (A15). One entry per target, skipped as above when stale.
        let with_props: HashSet<&str> = props.iter().filter_map(|p| p.target.as_deref()).collect();
        let mut only_requires: Vec<(&str, &str)> = reqs
            .iter()
            .map(|row| (spec_target(row), row.as_str()))
            .filter(|(t, _)| !with_props.contains(t))
            .collect();
        only_requires.sort();
        let mut done: HashSet<&str> = HashSet::new();
        for (t, row) in only_requires {
            if done.contains(t)
                || in_todo(&self.conn, Kind::Term, t)?
                || in_todo(&self.conn, Kind::Spec, row)?
            {
                continue;
            }
            done.insert(t);
            out.extend(target_todo(
                t,
                &target_implementation(&self.conn, &view, t)?,
            ));
        }
        for ((kind, name), props) in failing {
            out.push(TodoItem {
                kind,
                name,
                reason: format!("spec.failed: {}", props.join(", ")),
                holes: Vec::new(),
                fix: None,
            });
        }
        Ok(out)
    }
}

/// The todo entry a spec's target gets from what its spec is checked against, before the effect
/// rule: `spec.unimplemented` (on the spec) or `spec.type_mismatch` (on the definition).
fn target_todo(t: &str, imp: &Implementation) -> Option<TodoItem> {
    match imp {
        Implementation::Missing => Some(TodoItem {
            kind: Kind::Spec,
            name: t.to_string(),
            reason: format!("spec.unimplemented: `{t}` has a spec but no definition"),
            holes: Vec::new(),
            fix: None,
        }),
        Implementation::Mismatch {
            expected, actual, ..
        } => Some(TodoItem {
            kind: Kind::Term,
            name: t.to_string(),
            reason: format!(
                "spec.type_mismatch: its spec wants {expected}, but it has type {actual}"
            ),
            holes: Vec::new(),
            fix: None,
        }),
        _ => None,
    }
}
