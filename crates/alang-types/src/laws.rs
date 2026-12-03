//! V8: an effect's laws (spec §2) and conformance of a handler to them (§3).
//!
//! A law is `(fn (x…) BOOL)` performing only its effect's operations: no builtin effect, no
//! other user effect. Conformance of handler H to law `(fn (x…) BODY)` is the property
//! `(fn (x…) (H (fn () BODY)))`, an ordinary law once elaborated (refines-style).

use alang_syntax::{AstPath, Diagnostic, Expr, prop_name};

use crate::effects::property_effects;
use crate::env::Env;
use crate::program::{CheckedDef, check_expr_at};
use crate::property::{ints, property_params};
use crate::refines::{peel, term_type};
use crate::ty::{Tvs, Ty};

/// A conformance row's property, checked, and the expression it was checked from.
#[derive(Debug, Clone)]
pub struct Conformed {
    pub checked: CheckedDef,
    pub expr: Expr,
}

/// Where a law's diagnostics point: `EFFECT/LAW/body`, the body of its row `EFFECT/LAW`.
pub fn law_root(effect: &str, law: &str) -> AstPath {
    AstPath::root(prop_name(effect, law)).body()
}

fn bad_law(effect: &str, law: &str, why: &str) -> Diagnostic {
    Diagnostic::new("effect.bad_law", format!("law `{law}` of `{effect}` {why}"))
        .at_path(&law_root(effect, law))
        .hint("write a law as (fn (x ...) BOOL-EXPR) over the effect's operations")
}

/// Checks law `law` of `effect` (its body `body`).
pub fn check_effect_law(
    env: &Env,
    effect: &str,
    law: &str,
    body: &Expr,
) -> Result<CheckedDef, Vec<Diagnostic>> {
    if !matches!(body, Expr::Fn(..)) {
        return Err(vec![bad_law(effect, law, "is not a function")]);
    }
    let root = law_root(effect, law);
    let checked = check_expr_at(env, body, &root.to_string())?;
    if property_params(&ints(&checked.scheme.ty), false).is_none() {
        return Err(vec![bad_law(effect, law, "does not return Bool")]);
    }
    let (labels, user) = property_effects(env, &checked.scheme, checked.effects, None);
    let others: Vec<String> = user
        .into_iter()
        .map(|u| u.name)
        .filter(|n| n != effect)
        .collect();
    if !labels.is_empty() || !others.is_empty() {
        let mut shown: Vec<String> = labels.names().into_iter().map(String::from).collect();
        shown.extend(others);
        return Err(vec![
            Diagnostic::new(
                "effect.law_effects",
                format!(
                    "law `{law}` of `{effect}` has effects [{}]: a law may perform only `{effect}`'s operations",
                    shown.join(" ")
                ),
            )
            .at_path(&root)
            .hint(format!(
                "a law runs under every handler that conforms to `{effect}`: keep it total and pure apart from `{effect}`'s operations"
            )),
        ]);
    }
    Ok(checked)
}

/// The shape a handler of `effect` must have, as the hint shows it.
fn shape(effect: &str) -> String {
    format!("(-> (-> Unit (! [{effect} | e] a)) (! e a))")
}

fn not_a_handler(handler: &str, effect: &str, why: &str, root: &str) -> Diagnostic {
    Diagnostic::new(
        "conforms.not_a_handler",
        format!("`{handler}` is not a handler of `{effect}`: {why}"),
    )
    .at_path(&AstPath::root(root))
    .hint(format!(
        "a handler takes the computation as a thunk and handles `{effect}` in it, with the type {}, like (fn (th) (handle (th unit) …))",
        shape(effect)
    ))
}

/// Whether `t` takes exactly one argument, a thunk (`(fn () …)`, typed `(-> Unit …)`) whose
/// row has `effect`.
fn takes_thunk_of(env: &Env, tvs: &Tvs, t: &Ty, effect: &str) -> bool {
    let (args, _) = peel(tvs, t);
    let [arg] = args.as_slice() else {
        return false;
    };
    let Ty::Fun(unit, row, _) = tvs.zonk(arg) else {
        return false;
    };
    let has_effect = matches!(&*row, Ty::Row(_, user, _) if user.iter().any(|u| u.name == effect));
    has_effect && tvs.clone().unify(env, &unit, &Ty::unit()).is_ok()
}

/// Conformance of `handler` to law `law` (`body`) of `effect`, rooted at `HANDLER/LAW`.
///
/// Precondition: the law was checked with `check_effect_law`, and `handler` and `effect` are
/// full (resolved) names. The handler may leave residual effects (e.g. `io`); the property
/// effect rule judges them on the result.
pub fn elaborate_conformance(
    env: &Env,
    handler: &str,
    effect: &str,
    law: &str,
    body: &Expr,
) -> Result<Conformed, Vec<Diagnostic>> {
    let root = prop_name(handler, law);
    let Expr::Fn(params, inner) = body else {
        return Err(vec![bad_law(effect, law, "is not a function")]);
    };
    if params.iter().any(|p| p == handler) {
        return Err(vec![
            Diagnostic::new(
                "conforms.shadowed",
                format!("law `{law}` of `{effect}` binds `{handler}`, the handler's own name"),
            )
            .at_path(&AstPath::root(&root))
            .hint("rename the law's parameter"),
        ]);
    }
    let mut tvs = Tvs::new();
    let t = term_type(env, &mut tvs, handler, &root)?;
    if !takes_thunk_of(env, &tvs, &t, effect) {
        return Err(vec![not_a_handler(
            handler,
            effect,
            "its type does not take such a thunk",
            &root,
        )]);
    }
    let expr = Expr::Fn(
        params.clone(),
        Box::new(Expr::App(
            Box::new(Expr::Var(handler.to_string())),
            vec![Expr::Fn(vec![], inner.clone())],
        )),
    );
    // Other diagnostics point at `HANDLER/LAW/…` as they are.
    let checked = check_expr_at(env, &expr, &root)?;
    let (_, user) = property_effects(env, &checked.scheme, checked.effects, None);
    if user.iter().any(|u| u.name == effect) {
        return Err(vec![not_a_handler(
            handler,
            effect,
            "it leaves the effect unhandled",
            &root,
        )]);
    }
    Ok(Conformed { checked, expr })
}
