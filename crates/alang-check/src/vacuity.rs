//! Properties that cannot fail because of their subject, and conditional properties whose
//! precondition is rarely true.

use alang_store::{HCore, HDef, TermRef};
use alang_syntax::{Expr, Form, Lit, Pattern, parse_forms};

fn binds(p: &Pattern, name: &str) -> bool {
    match p {
        Pattern::Var(n) => n == name,
        Pattern::Ctor(_, ps) => ps.iter().any(|q| binds(q, name)),
        Pattern::Wild | Pattern::Lit(_) => false,
    }
}

/// Whether `name` occurs free in `e`.
pub fn mentions(e: &Expr, name: &str) -> bool {
    match e {
        Expr::Lit(_) => false,
        Expr::Var(n) => n == name,
        Expr::Ctor(_, args) => args.iter().any(|a| mentions(a, name)),
        Expr::App(h, args) => mentions(h, name) || args.iter().any(|a| mentions(a, name)),
        Expr::Fn(params, b) => !params.iter().any(|p| p == name) && mentions(b, name),
        Expr::Let(bs, b) => {
            for (n, v) in bs {
                if mentions(v, name) {
                    return true;
                }
                if n == name {
                    return false;
                }
            }
            mentions(b, name)
        }
        Expr::If(c, t, f) => mentions(c, name) || mentions(t, name) || mentions(f, name),
        Expr::Match(s, arms) => {
            mentions(s, name)
                || arms
                    .iter()
                    .any(|a| !binds(&a.pat, name) && mentions(&a.rhs, name))
        }
        Expr::The(_, x) | Expr::Quote(x) | Expr::Splice(x) => mentions(x, name),
    }
}

/// For a spec row's stored source `(spec TARGET : T (prop P E))`: whether `E` never uses
/// `TARGET`.
pub fn unused_subject(source: &str, target: &str) -> bool {
    match parse_forms(source).as_deref() {
        Ok([Form::Spec(s)]) => s.props.iter().all(|p| !mentions(&p.body, target)),
        _ => false,
    }
}

fn has_local(c: &HCore) -> bool {
    match c {
        HCore::Ref {
            target: TermRef::Local(_),
            ..
        } => true,
        HCore::Lit(_) | HCore::Var { .. } | HCore::Ref { .. } | HCore::Builtin { .. } => false,
        HCore::Ctor { args, .. } => args.iter().any(has_local),
        HCore::App(f, x) => has_local(f) || has_local(x),
        HCore::Lam { body, .. } => has_local(body),
        HCore::Let { value, body, .. } => has_local(value) || has_local(body),
        HCore::If(a, b, d) => has_local(a) || has_local(b) || has_local(d),
        HCore::Match { scrut, arms, .. } => {
            has_local(scrut) || arms.iter().any(|(_, r)| has_local(r))
        }
        HCore::Quote(x) | HCore::Splice(x) => has_local(x),
    }
}

/// `c` with its conditional `(if PRE BODY true)`, found under leading lambdas and lets,
/// replaced by `PRE`.
fn pre_of(c: &HCore) -> Option<HCore> {
    match c {
        HCore::Lam { param_ty, body } => Some(HCore::Lam {
            param_ty: param_ty.clone(),
            body: Box::new(pre_of(body)?),
        }),
        HCore::Let {
            tparams,
            value,
            body,
        } => Some(HCore::Let {
            tparams: tparams.clone(),
            value: value.clone(),
            body: Box::new(pre_of(body)?),
        }),
        HCore::If(pre, _, otherwise) if matches!(**otherwise, HCore::Lit(Lit::Bool(true))) => {
            Some((**pre).clone())
        }
        _ => None,
    }
}

/// For a conditional property, the same property computing only its precondition: same
/// parameters, same scope, returning `PRE`. `None` for other properties.
pub fn precondition(def: &HDef) -> Option<HDef> {
    if has_local(&def.body) {
        return None;
    }
    Some(HDef {
        scheme: def.scheme.clone(),
        tyvars: def.tyvars.clone(),
        body: pre_of(&def.body)?,
    })
}
