//! What evaluation needs from the codebase: a checker environment and a resolver from one load.

use std::collections::HashMap;

use alang_syntax::{AstPath, Diagnostic, Directives, Expr};
use alang_types::{CheckedDef, Env, Scheme, Shape};

use crate::batch::Resolve;
use crate::convert::Ctx;
use crate::db::{MemberRef, internal};
use crate::hash::Hash;
use crate::hir::HDef;
use crate::resolve::{Resolver, Scope};
use crate::view::{View, def_scheme};

/// The current namespace, loaded once. An expression checked against `env()` and converted with
/// `convert` sees every name exactly as the checker did.
pub struct EvalContext {
    view: View,
}

impl EvalContext {
    pub(crate) fn new(view: View) -> Self {
        EvalContext { view }
    }

    pub fn env(&self) -> &Env {
        &self.view.env
    }

    pub fn resolver(&self) -> &dyn Resolve {
        &self.view
    }

    /// `e`, an `eval`/`typeof` expression with directives `d`, with its names resolved to full
    /// names (namespaces spec §4).
    pub fn resolve_expr(&self, d: &Directives, e: &Expr) -> Result<Expr, Vec<Diagnostic>> {
        let scope = Scope::from_env(self.env());
        let at_expr = |ds: Vec<Diagnostic>| -> Vec<Diagnostic> {
            ds.into_iter()
                .map(|d| match d.path {
                    Some(_) => d,
                    None => d.at_path(&AstPath::root("expr")),
                })
                .collect()
        };
        Resolver::new(&scope, d)
            .map_err(at_expr)?
            .resolve_expr(e)
            .map_err(at_expr)
    }

    /// Checks `e`, resolved by `resolve_expr`, as an `eval`/`typeof` expression. Unknown names
    /// std has are hinted at the std name (`alang_types::check_expr` plus that).
    pub fn check_expr(&self, e: &Expr) -> Result<CheckedDef, Vec<Diagnostic>> {
        alang_types::check_expr(self.env(), e)
            .map_err(|ds| crate::resolve::with_std_hints(self.env(), ds))
    }

    /// The handler a program edge leaving the user effects `labels` unhandled runs inside: std's
    /// `with-real-fs` when they are exactly std's Fs, else `None` (V8 Q1 = A). Eval and typeof
    /// apply it through `check_edge_expr`, build to `(main unit)`, and define-time warnings
    /// about `main` skip what it handles.
    pub fn edge_handler(&self, labels: &[String]) -> Option<String> {
        crate::view::edge_handler(&self.view, labels)
    }

    /// Whether the user effects `labels` include std's Fs, which `edge_handler` matches.
    pub fn leaves_std_fs(&self, labels: &[String]) -> bool {
        crate::view::leaves_std_fs(&self.view, labels)
    }

    /// The hint of a program edge refused for leaving the user effects `labels` unhandled:
    /// `hint`, and when they include std's Fs (with others, or `edge_handler` would have
    /// taken them), how to handle the rest. Eval and build both give it.
    pub fn edge_refusal_hint(&self, labels: &[String], hint: &str) -> String {
        if self.edge_handler(labels).is_none() && self.leaves_std_fs(labels) {
            format!(
                "{hint}. Fs alone is handled here by with-real-fs; handle the others with \
                 (handle …), or wrap in (with-real-fs (fn () …)) yourself"
            )
        } else {
            hint.to_string()
        }
    }

    /// The user effects evaluating `e` performs, as the labels of the thunk `(fn () e)`'s row
    /// (a thunk is never refused for its effects); `None` when the thunk does not check.
    pub fn edge_labels(&self, e: &Expr) -> Option<Vec<String>> {
        let thunk = Expr::Fn(Vec::new(), Box::new(e.clone()));
        let t = alang_types::check_expr(self.env(), &thunk).ok()?;
        Some(alang_types::user_spine_labels(&t.scheme))
    }

    /// `check_expr` for an evaluated expression, a program edge: when `e` is refused only for
    /// leaving std's Fs unhandled, it is checked again as `(with-real-fs (fn () e))`, which is
    /// what then runs (V8 Q1 = A). Any other refusal, or Fs with another unhandled effect, is
    /// `check_expr`'s, with `edge_refusal_hint`; so is a wrapped expression that fails to
    /// check. The wrapped expression's nodes map back to `e`'s source (`SourceMap::for_expr`).
    pub fn check_edge_expr(&self, e: &Expr) -> Result<CheckedDef, Vec<Diagnostic>> {
        let mut ds = match self.check_expr(e) {
            Ok(c) => return Ok(c),
            Err(ds) => ds,
        };
        if !ds.iter().any(|d| d.code == "type.unhandled_effect") {
            return Err(ds);
        }
        let Some(labels) = self.edge_labels(e) else {
            return Err(ds);
        };
        if let Some(h) = self.edge_handler(&labels) {
            return self.check_expr(&edge_wrap(&h, e)).map_err(|_| ds);
        }
        for d in ds.iter_mut().filter(|d| d.code == "type.unhandled_effect") {
            let hint = d.hint.take().unwrap_or_default();
            d.hint = Some(self.edge_refusal_hint(&labels, &hint));
        }
        Err(ds)
    }

    /// Converts an expression checked against `env()` (an anonymous, non-recursive definition)
    /// to the hashed IR.
    pub fn convert(&self, d: &CheckedDef) -> Result<HDef, Diagnostic> {
        let none = HashMap::new();
        let ctx = Ctx {
            data_local: &[],
            term_local: &[],
            data: &none,
            terms: &none,
            effects: &HashMap::new(),
            mentioned: &Default::default(),
            external: &self.view,
        };
        ctx.def(d)
            .map_err(|e| internal(format!("cannot convert the expression: {e:?}")))
    }

    /// The shapes of a paused frame's locals (`Session::frame_shapes`), their data types named
    /// as `env()` names them (D1.5). A type the view has no name for reads as unknown.
    pub fn name_shapes(
        &self,
        held: Vec<(String, Shape<(Hash, u32)>)>,
    ) -> Vec<(String, Shape<String>)> {
        let names = &self.view.data_names;
        held.into_iter()
            .map(|(n, s)| {
                let s = s.named(&mut |&(hash, idx): &(Hash, u32)| {
                    names.get(&MemberRef { hash, idx }).cloned()
                });
                (n, s)
            })
            .collect()
    }

    /// The scheme of `def`, a member of term group `group` (current or an old version), as the
    /// checker sees it in `env()`: data types under their current names, or `Name#hash` for old
    /// versions still in the view. `None` if it mentions a data type the view does not contain.
    pub fn scheme_of(&self, def: &HDef, group: Hash) -> Option<Scheme> {
        def_scheme(def, group, self.view.ty_names()).ok()
    }
}

/// `(handler (fn () e))`: a program edge `e` run inside `handler` (`EvalContext::edge_handler`).
pub fn edge_wrap(handler: &str, e: &Expr) -> Expr {
    Expr::App(
        Box::new(Expr::Var(handler.to_string())),
        vec![Expr::Fn(Vec::new(), Box::new(e.clone()))],
    )
}
