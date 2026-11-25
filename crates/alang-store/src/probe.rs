//! `debug_eval`'s typing (debugger plan A13): the expression is checked *in place*, inside the
//! frame's own member source, so it sees exactly the scope and types it would have there.

use alang_syntax::{
    AstPath, DefDecl, Diagnostic, Expr, Form, Lit, TopLevel, parse_eval, parse_forms,
};
use alang_types::{CheckedDef, check_expr_at, check_program, type_text};

use crate::codebase::Codebase;
use crate::context::EvalContext;
use crate::db::{Kind, MemberRef, internal, member};
use crate::hash::Hash;
use crate::hir::{Binder, HCore, HDef, HScheme, HTy, NodeId, TyRef, pattern_binders};
use crate::props::property_expr;
use crate::srcmap::{SourceMap, path_at, replace_at};

/// Where a frame is: in a stored member, or in the evaluated expression (its source and HIR).
pub enum ProbeAt<'a> {
    Member(Hash, u32),
    Entry(&'a str, &'a HDef),
}

/// An expression checked at a frame's node.
#[derive(Debug, Clone)]
pub struct Probe {
    /// `(fn (b₀ … bₘ₋₁) EXPR)` as HIR: one lambda per binder in scope, outermost first.
    pub def: HDef,
    /// The binders in scope, outermost first (the lambdas' order), with their source names and
    /// whether EXPR uses each.
    pub scope: Vec<(Binder, String, bool)>,
    /// EXPR's type, as `typeof` prints types. EXPR is not generalized (it is a lambda's
    /// argument in the probe), so a type variable nothing constrains prints as `Unit`.
    pub type_text: String,
}

/// The name the probe binds EXPR to. `%` is not valid in source, so it clashes with nothing.
const DEBUG: &str = "%debug";

/// Added to a probe's diagnostics that are not about EXPR.
const STALE: &str = "this frame's definition no longer type-checks against the current image";

/// What the frame's member is checked as.
enum Checkable {
    /// A definition: checked as a definition named `NAME%debug`.
    Def(DefDecl),
    /// A property's expression, or the evaluated expression, checked at this root.
    Expr(Expr, String),
}

impl Checkable {
    fn root_mut(&mut self) -> &mut Expr {
        match self {
            Checkable::Def(d) => &mut d.body,
            Checkable::Expr(e, _) => e,
        }
    }

    /// The path the walked root expression is checked at.
    fn root_path(&self) -> AstPath {
        match self {
            Checkable::Def(d) => AstPath::root(format!("{}{DEBUG}", d.name)).body(),
            Checkable::Expr(_, root) => AstPath::root(root.clone()),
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

/// Whether HIR `h`, `depth` binders inside the probe's scope, uses the scope's binder that is
/// `j` binders out from the scope's innermost.
fn uses(h: &HCore, depth: u32, j: u32) -> bool {
    match h {
        HCore::Var { index, .. } => *index == depth + j,
        HCore::Lit(_) | HCore::Ref { .. } | HCore::Builtin { .. } => false,
        HCore::Ctor { args, .. } => args.iter().any(|a| uses(a, depth, j)),
        HCore::App(f, a) => uses(f, depth, j) || uses(a, depth, j),
        HCore::Lam { body, .. } => uses(body, depth + 1, j),
        HCore::Let { value, body, .. } => uses(value, depth, j) || uses(body, depth + 1, j),
        HCore::If(c, t, e) => uses(c, depth, j) || uses(t, depth, j) || uses(e, depth, j),
        HCore::Match { scrut, arms, .. } => {
            uses(scrut, depth, j)
                || arms
                    .iter()
                    .any(|(p, b)| uses(b, depth + pattern_binders(p), j))
        }
        HCore::Quote(b) | HCore::Splice(b) => uses(b, depth, j),
    }
}

/// `t` without its outermost `forall`: a probe's type variables are the frame's own, in scope.
fn unquantified(t: alang_syntax::Type) -> alang_syntax::Type {
    match t {
        alang_syntax::Type::Forall(_, body) => *body,
        t => t,
    }
}

impl Codebase {
    /// Checks `expr` at node `node` of the frame's member (A13): the member's source is
    /// re-checked with the node's expression `E` replaced by `((fn (%debug) E) EXPR)` (a
    /// lambda rather than a `let`, so the checked code records EXPR's type). EXPR's names are
    /// resolved as if the binders in scope were locals. Errors in EXPR come back at `expr/…`
    /// paths; any other error means the member no longer checks, and says so in its hint.
    pub fn debug_probe(
        &self,
        cx: &EvalContext,
        at: ProbeAt,
        node: NodeId,
        expr: &str,
    ) -> Result<Probe, Vec<Diagnostic>> {
        let (map, mut code, group) = match at {
            ProbeAt::Member(h, i) => {
                let map = self.source_map(&h, i).map_err(one)?;
                (map, self.checkable(cx, h, i)?, h)
            }
            ProbeAt::Entry(src, def) => {
                let map = SourceMap::for_expr(src, def).map_err(one)?;
                let (d, e) = parse_eval(src).map_err(one)?;
                let e = cx.resolve_expr(&d, &e)?;
                (map, Checkable::Expr(e, "expr".into()), Hash::of(b""))
            }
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

        // EXPR, its names resolved with the scope's binders as locals (they shadow globals).
        let (d, e) = parse_eval(expr).map_err(one)?;
        let names: Vec<String> = scope.iter().map(|(_, s)| s.clone()).collect();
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
        let Expr::Fn(_, e) = resolved else {
            return Err(one(internal("resolving a lambda gave something else")));
        };

        // The probe: the member with EXPR inserted at the frame's node.
        let expr_path = path_at(code.root_path(), &steps).arg(0).to_string();
        let def_root = match &code {
            Checkable::Def(d) => Some((format!("{}{DEBUG}", d.name), d.name.clone())),
            Checkable::Expr(..) => None,
        };
        let inserted = replace_at(code.root_mut(), &steps, |orig| {
            Expr::App(
                Box::new(Expr::Fn(vec![DEBUG.to_string()], Box::new(orig))),
                vec![*e],
            )
        });
        if !inserted {
            return Err(one(internal(format!(
                "node {node} of `{}` has no expression in its source",
                map.name()
            ))));
        }
        let probe_root = code.root_mut().clone();
        let checked = check(cx, &code).map_err(|ds| {
            ds.into_iter()
                .map(|mut d| {
                    let p = d.path.clone().unwrap_or_default();
                    if let Some(q) = reprefix(&p, &expr_path, "expr") {
                        d.path = Some(q);
                        return d;
                    }
                    if let Some((from, to)) = &def_root
                        && let Some(q) = reprefix(&p, from, to)
                    {
                        d.path = Some(q);
                    }
                    d.hint = Some(match d.hint.take() {
                        Some(h) => format!("{STALE}; {h}"),
                        None => STALE.to_string(),
                    });
                    d
                })
                .collect::<Vec<_>>()
        })?;
        let hdef = cx.convert(&checked).map_err(one)?;

        // EXPR's HIR: the argument of the inserted application.
        let pm = SourceMap::build(DEBUG, AstPath::root(DEBUG), probe_root, &hdef.body)
            .map_err(|why| one(internal(format!("the probe has no source map: {why}"))))?;
        let nodes = hdef.body.preorder();
        let found = (0..pm.len() as NodeId).find_map(|k| match nodes[k as usize] {
            HCore::App(f, a) if pm.steps(k) == steps => match &**f {
                HCore::Lam { param_ty, .. } => Some((param_ty, a)),
                _ => None,
            },
            _ => None,
        });
        let Some((ty, value)) = found else {
            return Err(one(internal("the probe's expression was not found")));
        };

        let m = scope.len() as u32;
        let scope: Vec<(Binder, String, bool)> = scope
            .into_iter()
            .enumerate()
            .map(|(i, (b, name))| {
                let used = uses(value, 0, m - 1 - i as u32);
                (b, name, used)
            })
            .collect();
        // Lowering ignores types: the lambdas' parameter types and the scheme are placeholders.
        let unit = HTy::Con(TyRef::Builtin("Unit".into()), vec![]);
        let mut body = (**value).clone();
        for _ in 0..m {
            body = HCore::Lam {
                param_ty: unit.clone(),
                body: Box::new(body),
            };
        }
        let type_text = {
            let shown = HDef {
                scheme: HScheme {
                    first_order: hdef.tyvars.clone(),
                    sendable: vec![false; hdef.tyvars.len()],
                    ty: ty.clone(),
                },
                tyvars: Vec::new(),
                body: HCore::Lit(Lit::Unit),
            };
            cx.scheme_of(&shown, group)
                .map(|s| type_text(&unquantified(s.to_surface())))
                .unwrap_or_else(|| "?".into())
        };
        Ok(Probe {
            def: HDef {
                scheme: HScheme {
                    first_order: Vec::new(),
                    sendable: Vec::new(),
                    ty: unit,
                },
                tyvars: hdef.tyvars,
                body,
            },
            scope,
            type_text,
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
                // An inferred polymorphic definition is checked at its own scheme, so EXPR
                // cannot narrow its type variables (they are skolems, as an annotation's are).
                if d.ann.is_none()
                    && let Some(def) = self.term_group(&hash).map_err(one)?.get(idx as usize)
                    && let Some(s) = cx.scheme_of(def, hash)
                    && !s.vars.is_empty()
                {
                    d.ann = Some(s.to_surface());
                }
                Ok(Checkable::Def(d))
            }
            (Kind::Law | Kind::Spec, form) => {
                let (e, root) = property_expr(cx.env(), &form)?;
                Ok(Checkable::Expr(e, root))
            }
            _ => Err(one(internal(
                "the member's stored source is not the form it was stored from",
            ))),
        }
    }
}

/// Checks the probe.
fn check(cx: &EvalContext, code: &Checkable) -> Result<CheckedDef, Vec<Diagnostic>> {
    match code {
        Checkable::Def(d) => {
            let d = DefDecl {
                name: format!("{}{DEBUG}", d.name),
                ..d.clone()
            };
            let mut c = check_program(cx.env(), &[TopLevel::Def(d)])?;
            c.defs
                .pop()
                .ok_or_else(|| one(internal("checking a definition gave none")))
        }
        Checkable::Expr(e, root) => check_expr_at(cx.env(), e, root),
    }
}
