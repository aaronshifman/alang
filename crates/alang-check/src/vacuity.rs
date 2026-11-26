//! Properties that cannot fail because of their subject, and conditional properties whose
//! precondition is rarely true.

use alang_store::{HCore, HDef, HPat, TermRef};
use alang_syntax::Lit;

/// How many variables a pattern binds (left to right, as the store numbers them).
fn binders(p: &HPat) -> u32 {
    match p {
        HPat::Bind => 1,
        HPat::Ctor { fields, .. } => fields.iter().map(binders).sum(),
        HPat::Wild | HPat::Lit(_) => 0,
    }
}

/// Whether `e` refers to the binder `depth` binders out from it (de Bruijn index `depth` at
/// `e`'s own level).
fn uses(e: &HCore, depth: u32) -> bool {
    match e {
        HCore::Var { index, .. } => *index == depth,
        HCore::Lam { body, .. } => uses(body, depth + 1),
        HCore::Let { value, body, .. } => uses(value, depth) || uses(body, depth + 1),
        HCore::Match { scrut, arms, .. } => {
            uses(scrut, depth) || arms.iter().any(|(p, b)| uses(b, depth + binders(p)))
        }
        HCore::Ctor { args, .. } => args.iter().any(|a| uses(a, depth)),
        HCore::App(f, x) => uses(f, depth) || uses(x, depth),
        HCore::If(a, b, c) => uses(a, depth) || uses(b, depth) || uses(c, depth),
        HCore::Quote(x) | HCore::Splice(x) => uses(x, depth),
        HCore::Lit(_) | HCore::Ref { .. } | HCore::Builtin { .. } => false,
        // V7 Phase B
        HCore::Op { .. } => false,
        // V7 Phase B: clauses and the return clause are lambda chains, which count their binders.
        HCore::Handle {
            body, clauses, ret, ..
        } => [&**body]
            .into_iter()
            .chain(clauses)
            .chain(ret.as_deref())
            .any(|c| uses(c, depth)),
    }
}

/// For a spec's stored property `(fn (TARGET) (let ((TARGET (the T TARGET))) BODY))`: whether
/// `BODY` never uses the implementation under test. Works on the hashed property, so names
/// (and shadowing) are already resolved to binders.
pub fn unused_subject(def: &HDef) -> bool {
    let HCore::Lam { body, .. } = &def.body else {
        return false;
    };
    match &**body {
        // The annotation `let` rebinds the subject; the property's body sees only that binder.
        HCore::Let { value, body, .. } if matches!(**value, HCore::Var { index: 0, .. }) => {
            !uses(body, 0)
        }
        b => !uses(b, 0),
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
        // V7 Phase B
        HCore::Op { .. } => false,
        // V7 Phase B
        HCore::Handle {
            body, clauses, ret, ..
        } => [&**body]
            .into_iter()
            .chain(clauses)
            .chain(ret.as_deref())
            .any(has_local),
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
        // A literal BODY is no condition: `(if BAD false true)` is just `(not BAD)`.
        HCore::If(pre, body, otherwise)
            if matches!(**otherwise, HCore::Lit(Lit::Bool(true)))
                && !matches!(**body, HCore::Lit(Lit::Bool(_))) =>
        {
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
        effects: def.effects.clone(),
        body: pre_of(&def.body)?,
    })
}
