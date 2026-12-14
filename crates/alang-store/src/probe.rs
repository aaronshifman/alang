//! `debug_eval`'s typing (debugger plan A13): the expression is checked *in place*, inside the
//! frame's own member source, so it sees exactly the scope and types it would have there.
//! Since D1.5 it is checked at the paused instance: the definition's type variables the
//! frame's locals' values show are those values' types while the expression is checked.

use alang_syntax::{
    AstPath, DefDecl, Diagnostic, Expr, Form, Lit, TopLevel, parse_eval, parse_forms, prop_name,
};
use alang_types::{
    CheckedDef, Env, Labels, Refused, Scheme, Shape, Ty, Watched, check_expr_at,
    check_expr_watching, check_program, check_program_watching, type_text,
};

use crate::codebase::Codebase;
use crate::context::EvalContext;
use crate::db::{Kind, MemberRef, internal, member};
use crate::hash::Hash;
use crate::hir::{Binder, HCore, HDef, HScheme, HTy, NodeId, TyRef, pattern_binders};
use crate::props::property_expr;
use crate::redefine::Redefinition;
use crate::requires::{requires_def, requires_shape};
use crate::srcmap::{Seg, SourceMap, path_at, path_name, replace_at};
use crate::view::member_name;

/// Where a frame is: in a stored member, in the evaluated expression (its source and HIR), or
/// in a debug session's redefinition (D2c), whose code is not stored.
#[derive(Clone, Copy)]
pub enum ProbeAt<'a> {
    Member(Hash, u32),
    Entry(&'a str, &'a HDef),
    /// A frame of a session's redefinition: typed in its source, at its member's scheme.
    Redefined(&'a Redefinition),
}

/// A paused frame's visible locals with what their values show of their types (D1.5),
/// outermost first: what `debug_probe_held` types an expression at.
pub type Held = [(String, Shape<String>)];

/// An expression checked at a frame's node.
#[derive(Debug, Clone)]
pub struct Probe {
    /// `(fn (b₀ … bₘ₋₁) EXPR)` as HIR: one lambda per binder in scope, outermost first.
    pub def: HDef,
    /// The binders in scope, outermost first (the lambdas' order), with their source names and
    /// whether EXPR uses each.
    pub scope: Vec<(Binder, String, bool)>,
    /// EXPR's type, as `typeof` prints types (with effect rows), at `instance`. EXPR is not
    /// generalized (it is a thunk's body in the probe), so a type variable nothing constrains
    /// prints as `Unit`.
    pub type_text: String,
    /// The labels of EXPR's effect row: what evaluating it may do. A tail the row may have
    /// (effects of a function in scope that the checker cannot name, such as a parameter's
    /// row variable) is not included; those are caught when they happen (`Machine.guard`).
    /// Never `io` or `async`: `debug_probe_held` refuses those.
    pub effects: Labels,
    /// The frame definition's type variables the locals' values showed, with their types
    /// here, in scheme order: EXPR was typed with them (D1.5).
    pub instance: Vec<(String, String)>,
    /// Notes for the reply: `debug.internal` when two locals' values disagreed on a variable,
    /// `debug.every_instance` when EXPR conflicted with the definition at the instance and
    /// was typed for every instance instead.
    pub notes: Vec<Diagnostic>,
}

/// A probe's type error that involves the frame definition's own type variables, which stay
/// rigid where no local's value showed them (D1.5): `Codebase::debug_polymorphic`.
#[derive(Debug, Clone, PartialEq)]
pub struct Polymorphic {
    /// The frame's definition, as `debug_frames` locations name it.
    pub def: String,
    /// Its quantified type variables that are one side of the clash.
    pub vars: Vec<String>,
    /// The locals in scope whose type mentions one of `vars`, outermost first.
    pub locals: Vec<String>,
}

/// The identifiers in printed type `t`: `(-> a (List b))` gives `->`, `a`, `List`, `b`.
fn type_words(t: &str) -> impl Iterator<Item = &str> {
    t.split(|c: char| c.is_whitespace() || "()[]{},|".contains(c))
        .filter(|w| !w.is_empty())
}

/// The name the probe binds EXPR to. `%` is not valid in source, so it clashes with nothing.
const DEBUG: &str = "%debug";

/// Added to a probe's diagnostics that are not about EXPR when the unchanged member fails too.
const STALE: &str = "this frame's definition no longer type-checks against the current image";

/// Added when only the probe fails, at a path outside EXPR: EXPR's type conflicts with a
/// later use of a local (a monomorphic local narrowed by EXPR, say).
const CONFLICT: &str = "the expression conflicts with how this frame's definition uses its locals";

/// What the frame's member is checked as.
#[derive(Clone)]
enum Checkable {
    /// A definition: checked as a definition named `NAME%debug`, its diagnostics reported at
    /// the paths of the name it has (`srcmap::path_name`, or the row of a requires row).
    Def(DefDecl, String),
    /// A property's expression, or the evaluated expression, checked at this root; `reroots`
    /// map its diagnostic paths back to the member's own (a spec property's wrapper, as
    /// `prepare_spec_prop` does).
    Expr {
        expr: Expr,
        root: String,
        reroots: Vec<(String, String)>,
    },
}

impl Checkable {
    fn root_mut(&mut self) -> &mut Expr {
        match self {
            Checkable::Def(d, _) => &mut d.body,
            Checkable::Expr { expr, .. } => expr,
        }
    }

    /// The path the walked root expression is checked at.
    fn root_path(&self) -> AstPath {
        match self {
            Checkable::Def(d, _) => AstPath::root(format!("{}{DEBUG}", d.name)).body(),
            Checkable::Expr { root, .. } => AstPath::root(root.clone()),
        }
    }

    /// Path prefixes to rewrite in diagnostics about the member, most specific first.
    fn reroots(&self) -> Vec<(String, String)> {
        match self {
            Checkable::Def(d, name) => vec![(format!("{}{DEBUG}", d.name), name.clone())],
            Checkable::Expr { reroots, .. } => reroots.clone(),
        }
    }
}

fn one(d: Diagnostic) -> Vec<Diagnostic> {
    vec![d]
}

/// `p` with its prefix `from` (whole segments) replaced by `to`, if it has it.
fn reprefix(p: &str, from: &str, to: &str) -> Option<String> {
    let rest = p.strip_prefix(from)?;
    (rest.is_empty() || rest.starts_with('/')).then(|| format!("{to}{rest}"))
}

/// `d` with `hint` put first.
fn with_hint(mut d: Diagnostic, hint: &str) -> Diagnostic {
    d.hint = Some(match d.hint.take() {
        Some(h) => format!("{hint}; {h}"),
        None => hint.to_string(),
    });
    d
}

/// Whether HIR `h`, `depth` binders inside the probe's scope, uses the scope's binder that is
/// `j` binders out from the scope's innermost.
fn uses(h: &HCore, depth: u32, j: u32) -> bool {
    match h {
        HCore::Var { index, .. } => *index == depth + j,
        HCore::Lit(_)
        | HCore::Ref { .. }
        | HCore::Builtin { .. }
        | HCore::Op { .. }
        | HCore::Hole { .. } => false,
        HCore::Ctor { args, .. } => args.iter().any(|a| uses(a, depth, j)),
        HCore::App(f, a) => uses(f, depth, j) || uses(a, depth, j),
        HCore::Lam { body, .. } => uses(body, depth + 1, j),
        HCore::Let { value, body, .. } => uses(value, depth, j) || uses(body, depth + 1, j),
        HCore::LetRec { binds, body } => {
            let d = depth + binds.len() as u32;
            binds.iter().any(|b| uses(&b.value, d, j)) || uses(body, d, j)
        }
        HCore::If(c, t, e) => uses(c, depth, j) || uses(t, depth, j) || uses(e, depth, j),
        HCore::Match { scrut, arms, .. } => {
            uses(scrut, depth, j)
                || arms
                    .iter()
                    .any(|(p, b)| uses(b, depth + pattern_binders(p), j))
        }
        HCore::Quote(b) | HCore::Splice(b) => uses(b, depth, j),
        // Clauses and the return clause are lambda chains, which count their own binders.
        HCore::Handle {
            body, clauses, ret, ..
        } => {
            uses(body, depth, j)
                || clauses.iter().any(|c| uses(c, depth, j))
                || ret.as_deref().is_some_and(|r| uses(r, depth, j))
        }
    }
}

/// `t` without its outermost `forall`: a probe's type variables are the frame's own, in scope.
fn unquantified(t: alang_syntax::Type) -> alang_syntax::Type {
    match t {
        alang_syntax::Type::Forall(_, body) => *body,
        t => t,
    }
}

/// `expr` parsed and resolved with `names` (the binders in scope) as locals, so they shadow
/// globals as they would in place.
fn resolve_in_scope(
    cx: &EvalContext,
    names: Vec<String>,
    expr: &str,
) -> Result<Expr, Vec<Diagnostic>> {
    let (d, e) = parse_eval(expr).map_err(one)?;
    let resolved = cx
        .resolve_expr(&d, &Expr::Fn(names, Box::new(e)))
        .map_err(|ds| {
            ds.into_iter()
                .map(|mut d| {
                    if let Some(p) = &d.path
                        && let Some(q) = reprefix(p, "expr/fn-body", "expr")
                    {
                        d.path = Some(q);
                    }
                    d
                })
                .collect::<Vec<_>>()
        })?;
    match resolved {
        Expr::Fn(_, e) => Ok(*e),
        _ => Err(one(internal("resolving a lambda gave something else"))),
    }
}

/// Said instead of the checker's hint when EXPR's row conflicts with a bare row variable: EXPR
/// both calls a function whose effects are a row variable of the frame's definition (a
/// parameter, say) and does something else (st, exn). That variable is rigid in the probe, so
/// the two cannot be combined in one row.
const OPEN_ROW: &str = "the effects of this frame's function parameters are only known at run time, so debug_eval cannot combine calling one with other effects (st, exn) in one expression; evaluate them separately";

/// Whether `row` (as a diagnostic prints it) is a bare row variable, with no labels: `e`.
fn bare_row(row: Option<&str>) -> bool {
    row.is_some_and(|r| !r.is_empty() && !r.starts_with('['))
}

/// The probe's diagnostics `ds`, as the user should see them. Those inside EXPR (at
/// `expr_path`) are EXPR's, at `expr/…`. The others are EXPR's too when the unchanged member
/// still checks (`stale` false): they are put at `expr`, saying EXPR conflicts with the
/// definition; otherwise the member itself no longer checks, and they keep its paths.
fn explain(
    ds: Vec<Diagnostic>,
    expr_path: &str,
    reroots: &[(String, String)],
    stale: bool,
) -> Vec<Diagnostic> {
    ds.into_iter()
        .map(|mut d| {
            let p = d.path.clone().unwrap_or_default();
            if let Some(q) = reprefix(&p, expr_path, "expr") {
                d.path = Some(q);
                if d.code == "type.effect_mismatch"
                    && (bare_row(d.expected.as_deref()) || bare_row(d.actual.as_deref()))
                {
                    d.hint = Some(OPEN_ROW.into());
                }
                return d;
            }
            if !stale {
                d.path = Some("expr".into());
                return with_hint(d, CONFLICT);
            }
            if let Some(q) = reroots.iter().find_map(|(from, to)| reprefix(&p, from, to)) {
                d.path = Some(q);
            }
            with_hint(d, STALE)
        })
        .collect()
}

/// Effects `debug_eval` never runs, whatever the objects involved (debugger plan A16): the
/// labels the sub-run's dynamic check (`Machine::check_pure`) refuses for every argument. `st`
/// is not here: a write is refused only to an object that existed before the sub-run.
const REFUSED: Labels = Labels::IO.union(Labels::ASYNC);

/// Refuses an expression whose row has a label `debug_eval` never runs (A16).
fn refuse_effects(effects: Labels) -> Result<(), Vec<Diagnostic>> {
    let bad = Labels::NAMED
        .iter()
        .filter(|(_, l)| REFUSED.contains(*l) && effects.contains(*l))
        .map(|(n, _)| format!("`{n}`"))
        .collect::<Vec<_>>();
    if bad.is_empty() {
        return Ok(());
    }
    Err(one(
        Diagnostic::new(
            "debug.eval_effect",
            format!(
                "the expression may perform {}; debug_eval only runs expressions without io or async",
                bad.join(" and ")
            ),
        )
        .at_path(&AstPath::root("expr"))
        .hint(format!(
            "its effects are {effects}; exn, div, and st on state the expression makes itself are allowed"
        )),
    ))
}

/// Refuses an expression that may perform a user effect (V7 H32, Q6): the sub-run can't reach
/// the program's handlers.
fn refuse_user_effects(user: &[String]) -> Result<(), Vec<Diagnostic>> {
    if user.is_empty() {
        return Ok(());
    }
    let names = user
        .iter()
        .map(|n| format!("`{n}`"))
        .collect::<Vec<_>>()
        .join(" and ");
    Err(one(
        Diagnostic::new(
            "debug.eval_effect",
            format!(
                "the expression may perform {names}; debug_eval runs apart from the program's handlers"
            ),
        )
        .at_path(&AstPath::root("expr"))
        .hint("evaluate a part that doesn't perform it, or handle it inside the expression with (handle …)"),
    ))
}

/// EXPR's type, as `typeof` prints types (rows included), from the type of the thunk it is
/// checked in (`thunk`, typed as `checked`'s scheme is). The frame's type variables are in
/// scope, so it is not quantified over them.
fn expr_type_text(checked: &CheckedDef, thunk: Ty) -> String {
    let Ty::Fun(_, _, ty) = thunk else {
        return "?".into();
    };
    let s = Scheme {
        // `Gen` indices are definition-wide (`CheckedDef.tyvars`), not only the scheme's.
        vars: checked.tyvars.clone(),
        rows: checked.scheme.rows,
        task_rows: vec![],
        ty: *ty,
    };
    type_text(&unquantified(s.to_surface()))
}

/// In the probe `hdef` (checked from `root`), the inserted application at `steps`: the
/// thunk's HIR (its argument).
fn find_probe_value(
    cb: &Codebase,
    hdef: &HDef,
    root: Expr,
    steps: &[Seg],
) -> Result<HCore, Vec<Diagnostic>> {
    let pm = SourceMap::build(DEBUG, AstPath::root(DEBUG), root, &hdef.body, cb)
        .map_err(|why| one(internal(format!("the probe has no source map: {why}"))))?;
    let nodes = hdef.body.preorder();
    (0..pm.len() as NodeId)
        .find_map(|k| match nodes[k as usize] {
            HCore::App(f, a) if pm.steps(k) == steps => match &**f {
                HCore::Lam { .. } => Some((**a).clone()),
                _ => None,
            },
            _ => None,
        })
        .ok_or_else(|| one(internal("the probe's expression was not found")))
}

impl Codebase {
    /// `debug_probe_held` without the frame's values: EXPR is typed for every instance of the
    /// frame's definition, as before D1.5. For where there are no paused values to read; a
    /// paused frame's `debug_eval` uses `debug_probe_held`.
    pub fn debug_probe(
        &self,
        cx: &EvalContext,
        at: ProbeAt,
        node: NodeId,
        expr: &str,
    ) -> Result<Probe, Vec<Diagnostic>> {
        self.debug_probe_held(cx, at, node, expr, &[])
    }

    /// Checks `expr` at node `node` of the frame's member (A13): the member's source is
    /// re-checked with the node's expression `E` replaced by `((fn (%debug) E) (fn () EXPR))`.
    /// The lambda (rather than a `let`) makes the checked code record EXPR's type. The thunk
    /// gives EXPR a row of its own: checked in place, EXPR's effects would be the member's,
    /// which is checked at its exact scheme (so a pure definition would refuse any effect).
    /// The thunk's row is EXPR's effects, refused here when they include io or async (A16).
    /// EXPR's names are resolved as if the binders in scope were locals. Errors come back at
    /// `expr/…` paths (see `explain`), unless the member itself no longer checks, which their
    /// hint says. Each of the definition's type variables that `held` shows is concrete while
    /// EXPR is checked (D1.5); the rest of the definition is checked as before. When that
    /// fails but EXPR checks without `held`, EXPR is typed for every instance (an empty
    /// `instance`): the instance can only clash with the definition's own uses there.
    pub fn debug_probe_held(
        &self,
        cx: &EvalContext,
        at: ProbeAt,
        node: NodeId,
        expr: &str,
        held: &Held,
    ) -> Result<Probe, Vec<Diagnostic>> {
        let (map, original) = match at {
            ProbeAt::Member(h, i) => {
                let map = self.source_map(&h, i).map_err(one)?;
                (map, self.checkable(cx, h, i)?)
            }
            ProbeAt::Entry(src, def) => {
                let map = SourceMap::for_expr(src, def, self).map_err(one)?;
                let (d, e) = parse_eval(src).map_err(one)?;
                let expr = cx.resolve_expr(&d, &e)?;
                let code = Checkable::Expr {
                    expr,
                    root: "expr".into(),
                    reroots: Vec::new(),
                };
                (map, code)
            }
            ProbeAt::Redefined(r) => (r.map.clone(), redefined(cx, r)?),
        };
        if node as usize >= map.len() {
            return Err(one(internal(format!(
                "node {node} is not in `{}`",
                map.name()
            ))));
        }
        let n = map.outermost(node);
        let steps = map.steps(n);
        let scope = map.scope(n);
        let names = scope.iter().map(|(_, s)| s.clone()).collect();
        let e = resolve_in_scope(cx, names, expr)?;

        // The probe: the member with EXPR inserted at the frame's node.
        let mut code = original.clone();
        let thunk_path = path_at(code.root_path(), &steps).arg(0);
        let expr_path = thunk_path.fn_body().to_string();
        let inserted = replace_at(code.root_mut(), &steps, |orig| {
            Expr::App(
                Box::new(Expr::Fn(vec![DEBUG.to_string()], Box::new(orig))),
                vec![Expr::Fn(Vec::new(), Box::new(e))],
            )
        });
        if !inserted {
            return Err(one(internal(format!(
                "node {node} of `{}` has no expression in its source",
                map.name()
            ))));
        }
        let explained = |ds| {
            let stale = check(cx, &original, None, &[]).is_err();
            explain(ds, &expr_path, &original.reroots(), stale)
        };
        // `every`: EXPR was typed for every instance, though the frame's values showed some of
        // its definition's type variables.
        let ((checked, thunk_info), every) = match check(cx, &code, Some(&thunk_path), held) {
            Ok(r) => (r, false),
            // Nothing assumed (no values, or none that shows a variable): the check without
            // the values is this one.
            Err(r) if !r.assumed => return Err(explained(r.diagnostics)),
            // At the instance, EXPR can fix an outer unification variable to a concrete type
            // that the definition's later use, still at the rigid variable, then clashes
            // with (N1). Typed for every instance, as before D1.5, EXPR is still sound here,
            // so that typing is used instead.
            Err(Refused {
                diagnostics: refined,
                ..
            }) => match check(cx, &code, Some(&thunk_path), &[]) {
                Ok(r) => (r, true),
                // Both fail. An error inside EXPR at the instance is EXPR's own, and the one
                // to report: the instance only made EXPR's types more concrete, and the
                // reply's hint (`debug_polymorphic`) explains the variables left rigid at it.
                // An error outside EXPR at the instance is a conflict the instance caused,
                // which says nothing about EXPR, so the error without it is reported, saying
                // why.
                Err(Refused {
                    diagnostics: plain, ..
                }) => {
                    let inside = refined.iter().any(|d| {
                        d.path
                            .as_deref()
                            .is_some_and(|p| reprefix(p, &expr_path, "").is_some())
                    });
                    if inside {
                        return Err(explained(refined));
                    }
                    let why = format!(
                        "at the paused instance this expression conflicts with how `{}` uses \
                         its locals, so it is typed for every instance",
                        map.name()
                    );
                    let ds = explained(plain);
                    return Err(ds.into_iter().map(|d| with_hint(d, &why)).collect());
                }
            },
        };
        let thunk_info =
            thunk_info.ok_or_else(|| one(internal("the probe's thunk was not checked")))?;
        let effects = thunk_info.labels;
        refuse_effects(effects)?;
        refuse_user_effects(&thunk_info.user)?;
        let mut notes: Vec<Diagnostic> = thunk_info
            .clashes
            .iter()
            .map(|v| {
                Diagnostic::new(
                    "debug.internal",
                    format!(
                        "the frame's locals disagree on what `{v}` is, so it was left as a type variable"
                    ),
                )
            })
            .collect();
        if every {
            notes.push(Diagnostic::new(
                "debug.every_instance",
                format!(
                    "typed for every instance: at the paused instance, the expression conflicts \
                     with how `{}` uses its locals",
                    map.name()
                ),
            ));
        }
        let instance = thunk_info.instance;
        let type_text = expr_type_text(&checked, thunk_info.ty);
        let hdef = cx.convert(&checked).map_err(one)?;
        let thunk = find_probe_value(self, &hdef, code.root_mut().clone(), &steps)?;
        // EXPR is the thunk's body. The thunk is applied (to `()`, as a zero-argument call
        // is), so the scope's de Bruijn indices stay as they are inside it.
        let value = HCore::App(Box::new(thunk), Box::new(HCore::Lit(Lit::Unit)));

        let m = scope.len() as u32;
        let scope: Vec<(Binder, String, bool)> = scope
            .into_iter()
            .enumerate()
            .map(|(i, (b, name))| {
                let used = uses(&value, 0, m - 1 - i as u32);
                (b, name, used)
            })
            .collect();
        // Lowering ignores types: the lambdas' parameter types and the scheme are placeholders.
        let unit = HTy::Con(TyRef::Builtin("Unit".into()), vec![]);
        let mut body = value;
        for _ in 0..m {
            body = HCore::Lam {
                param_ty: unit.clone(),
                body: Box::new(body),
            };
        }
        Ok(Probe {
            def: HDef {
                scheme: HScheme {
                    first_order: Vec::new(),
                    sendable: Vec::new(),
                    rows: 0,
                    task_rows: Vec::new(),
                    ty: unit,
                },
                tyvars: hdef.tyvars,
                effects: vec![],
                body,
            },
            scope,
            type_text,
            effects,
            instance,
            notes,
        })
    }

    /// Why `d`, a `debug_probe_held` error at the same frame (with the same `held`), may
    /// surprise: it mentions a type variable the frame's definition is quantified over that no
    /// local's value showed (a skolem in the probe, D1.5), though at run time the frame has a
    /// concrete instance of it.
    /// The variables, and the locals in scope whose type, typed at `held`, still mentions them.
    /// `None` when it mentions none (or only ones the values showed), or the frame is not in a
    /// definition.
    pub fn debug_polymorphic(
        &self,
        cx: &EvalContext,
        at: ProbeAt,
        node: NodeId,
        d: &Diagnostic,
        held: &Held,
    ) -> Option<Polymorphic> {
        // Only EXPR's own errors: not those of a member that no longer checks.
        if d.code != "type.mismatch" || reprefix(d.path.as_deref()?, "expr", "").is_none() {
            return None;
        }
        let code = match at {
            ProbeAt::Member(h, i) => self.checkable(cx, h, i),
            ProbeAt::Redefined(r) => redefined(cx, r),
            ProbeAt::Entry(..) => return None,
        };
        let Ok(Checkable::Def(def, _)) = code else {
            return None;
        };
        // The definition's quantified variables (`annotation` flattens leading `forall`s).
        let mut quantified = Vec::new();
        let mut t = def.ann.as_ref()?;
        while let alang_syntax::Type::Forall(vs, body) = t {
            quantified.extend(vs.iter().cloned());
            t = body;
        }
        // The two types that clashed. A side that is a bare variable is a skolem (a
        // unification variable would have been bound); one merely mentioned inside a type
        // may be a unification variable that prints with the same name.
        let (e, a) = (d.expected.as_deref()?, d.actual.as_deref()?);
        let rest = d
            .message
            .strip_prefix(&format!("expected {e}, found {a}"))?;
        let (x, y) = match rest.strip_prefix(" (").and_then(|r| r.strip_suffix(')')) {
            Some(pair) => pair.split_once(" is not ")?,
            None if rest.is_empty() => (e, a),
            None => return None,
        };
        let vars: Vec<String> = quantified
            .into_iter()
            .filter(|v| v == x || v == y)
            .collect();
        if vars.is_empty() {
            return None;
        }
        // Not those the values showed: an error typed for every instance (`debug_probe_held`
        // falling back) has them rigid, though the frame's values show what they are. The
        // instance does not depend on EXPR, so `unit`'s is EXPR's.
        let instance = self
            .debug_probe_held(cx, at, node, "unit", held)
            .map(|p| p.instance)
            .unwrap_or_default();
        let vars: Vec<String> = vars
            .into_iter()
            .filter(|v| instance.iter().all(|(a, _)| a != v))
            .collect();
        if vars.is_empty() {
            return None;
        }
        let mentions = |t: &str, v: &str| type_words(t).any(|w| w == v);
        // Each local's type, as `debug_eval` of its name reports it. An inner binder shadows
        // an outer one of the same name, so each name is probed once.
        let stored;
        let map = match at {
            ProbeAt::Member(h, i) => {
                stored = self.source_map(&h, i).ok()?;
                &stored
            }
            ProbeAt::Redefined(r) => &r.map,
            ProbeAt::Entry(..) => return None,
        };
        if node as usize >= map.len() {
            return None;
        }
        let mut names: Vec<String> = Vec::new();
        for (_, n) in map.scope(map.outermost(node)) {
            names.retain(|m| *m != n);
            names.push(n);
        }
        let locals = names
            .into_iter()
            .filter(|n| {
                self.debug_probe_held(cx, at, node, n, held)
                    .is_ok_and(|p| vars.iter().any(|v| mentions(&p.type_text, v)))
            })
            .collect();
        Some(Polymorphic {
            def: map.name().to_string(),
            vars,
            locals,
        })
    }

    /// The checkable source of stored member `idx` of group `hash`: the expression its source
    /// map walks, in the form it was checked in.
    fn checkable(
        &self,
        cx: &EvalContext,
        hash: Hash,
        idx: u32,
    ) -> Result<Checkable, Vec<Diagnostic>> {
        let m = MemberRef { hash, idx };
        let row = member(&self.conn, m)
            .map_err(one)?
            .ok_or_else(|| one(internal(format!("no member {hash}:{idx}"))))?;
        let form = parse_forms(&row.source)
            .ok()
            .and_then(|fs| fs.into_iter().next())
            .ok_or_else(|| one(internal("the member's stored source does not parse")))?;
        match (row.kind, form) {
            (Kind::Term, Form::Top(TopLevel::Def(mut d))) => {
                // An unannotated definition is checked at its stored scheme, so EXPR cannot
                // narrow its parameters' types (type variables become skolems, as an
                // annotation's are).
                if d.ann.is_none()
                    && let Some(def) = self.term_group(&hash).map_err(one)?.get(idx as usize)
                    && let Some(s) = cx.scheme_of(def, hash)
                {
                    d.ann = Some(s.to_surface_exact());
                }
                // A renamed definition's diagnostics take its current name, as its source map's
                // paths do.
                let name = member_name(&self.conn, Kind::Term, m).map_err(one)?;
                let name = path_name(&name, &d.name);
                Ok(Checkable::Def(d, name))
            }
            // A requires row is checked as a definition of its body (`requires_def`).
            (Kind::Spec, Form::Spec(s)) if s.props.is_empty() && s.requires.len() == 1 => {
                let shape = requires_shape(&s.ty).ok_or_else(|| {
                    one(internal("a stored requires row's spec is not a function"))
                })?;
                let r = &s.requires[0];
                // It reports at the row.
                let row = prop_name(&s.name, &r.name);
                Ok(Checkable::Def(requires_def(&row, shape.ann, &r.body), row))
            }
            (Kind::Law | Kind::Spec, form) => {
                let (expr, root) = property_expr(&self.conn, cx.env(), &form)?;
                // As `prepare_spec_prop` reports a spec property's errors.
                let reroots = match &form {
                    Form::Spec(s) => vec![
                        (
                            format!("{root}/fn-body/bind[0]/ann"),
                            format!("{}/type", s.name),
                        ),
                        (format!("{root}/fn-body/let-body"), root.clone()),
                    ],
                    _ => Vec::new(),
                };
                Ok(Checkable::Expr {
                    expr,
                    root,
                    reroots,
                })
            }
            _ => Err(one(internal(
                "the member's stored source is not the form it was stored from",
            ))),
        }
    }
}

/// What a redefinition's member is checked as: its parsed source, at the scheme its new group
/// has (the old type, B1) when the source has no annotation, as `Codebase::checkable` checks
/// an unannotated stored member. Its diagnostics take the redefined name, as its map's paths do.
fn redefined(cx: &EvalContext, r: &Redefinition) -> Result<Checkable, Vec<Diagnostic>> {
    let Some(Form::Top(TopLevel::Def(mut d))) = parse_forms(&r.source)
        .ok()
        .and_then(|fs| fs.into_iter().next())
    else {
        return Err(one(internal(
            "the redefinition's source is not a definition",
        )));
    };
    if d.ann.is_none()
        && let Some(s) = r
            .group
            .get(r.new.1 as usize)
            .and_then(|def| cx.scheme_of(def, r.new.0))
    {
        d.ann = Some(s.to_surface_exact());
    }
    Ok(Checkable::Def(d, r.name.clone()))
}

/// A check's failure where no instance was assumed.
fn unassumed(diagnostics: Vec<Diagnostic>) -> Refused {
    Refused {
        diagnostics,
        assumed: false,
    }
}

/// Checks the probe (or the unchanged member), with what was found about the lambda at `at`
/// when it is given and there is one; the lambda's body is typed at `held` (D1.5).
fn check(
    cx: &EvalContext,
    code: &Checkable,
    at: Option<&AstPath>,
    held: &Held,
) -> Result<(CheckedDef, Option<Watched>), Refused> {
    let env = cx.env();
    check_unhinted(env, code, at, held).map_err(|r| Refused {
        diagnostics: crate::resolve::with_std_hints(env, r.diagnostics),
        ..r
    })
}

fn check_unhinted(
    env: &Env,
    code: &Checkable,
    at: Option<&AstPath>,
    held: &Held,
) -> Result<(CheckedDef, Option<Watched>), Refused> {
    match code {
        Checkable::Def(d, _) => {
            let forms = [TopLevel::Def(DefDecl {
                name: format!("{}{DEBUG}", d.name),
                ..d.clone()
            })];
            let (mut c, watched) = match at {
                Some(at) => check_program_watching(env, &forms, at, held)?,
                None => (check_program(env, &forms).map_err(unassumed)?, None),
            };
            let def = c
                .defs
                .pop()
                .ok_or_else(|| unassumed(one(internal("checking a definition gave none"))))?;
            Ok((def, watched))
        }
        Checkable::Expr { expr, root, .. } => match at {
            Some(at) => check_expr_watching(env, expr, root, at, held),
            None => Ok((check_expr_at(env, expr, root).map_err(unassumed)?, None)),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::srcmap::tests::map_of;

    /// A probe in a redefined member types against its source (B3), in scope of the new
    /// code's own binders, and at the old type when the source has no annotation.
    #[test]
    fn a_probe_types_in_a_redefinition() {
        let (cb, _) = map_of("(def g (fn (n) (* n 2)))", "g");
        let cx = cb.eval_context().unwrap();
        let r = cb
            .debug_redefinition(&cx, "g", "(def g (fn (n) (let ((k 3)) (* n k))))")
            .unwrap();
        let node = r.map.nodes_at("g/body/fn-body/let-body")[0];
        let p = cb
            .debug_probe(&cx, ProbeAt::Redefined(&r), node, "(+ k n)")
            .unwrap();
        assert_eq!(p.type_text, "Int");
        // Not a binder of the stored code's: `k` is the new code's, in scope as an `Int`.
        let e = cb
            .debug_probe(&cx, ProbeAt::Redefined(&r), node, "(+ k \"a\")")
            .unwrap_err();
        assert_eq!(e[0].code, "type.mismatch", "{e:#?}");
        assert!(e[0].path.as_deref().unwrap().starts_with("expr"), "{e:#?}");
        // A more general body is typed at the old type: `x` is an `Int` here.
        let id = cb
            .debug_redefinition(&cx, "g", "(def g (fn (x) x))")
            .unwrap();
        let node = id.map.nodes_at("g/body/fn-body")[0];
        let p = cb
            .debug_probe(&cx, ProbeAt::Redefined(&id), node, "x")
            .unwrap();
        assert_eq!(p.type_text, "Int");
    }

    /// `debug_polymorphic` explains a redefinition's rigid type variables by its own locals.
    #[test]
    fn a_redefinition_s_rigid_variables_are_explained() {
        let (cb, _) = map_of("(def f (fn (x) x))", "f");
        let cx = cb.eval_context().unwrap();
        let r = cb
            .debug_redefinition(&cx, "f", "(def f (fn (y) y))")
            .unwrap();
        let node = r.map.nodes_at("f/body/fn-body")[0];
        let e = cb
            .debug_probe(&cx, ProbeAt::Redefined(&r), node, "(+ y 1)")
            .unwrap_err();
        let p = cb
            .debug_polymorphic(&cx, ProbeAt::Redefined(&r), node, &e[0], &[])
            .unwrap_or_else(|| panic!("{e:#?}"));
        assert_eq!(
            (p.def.as_str(), p.vars.clone()),
            ("f", vec!["a".to_string()]),
            "{p:?}"
        );
        assert_eq!(p.locals, vec!["y".to_string()], "{p:?}");
    }
}
