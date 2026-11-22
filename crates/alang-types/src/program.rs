//! Entry points: standalone expressions and batches of top-level forms.

use alang_syntax::{AstPath, Diagnostic, Expr};

use crate::core::Core;
use crate::env::Env;
use crate::finalize::Finalizer;
use crate::infer::Checker;
use crate::ty::{Scheme, SchemeVar, Ty};

/// Checks a standalone expression (for `eval`/`typeof`). Its type is always generalized: nothing
/// else can refer to it, so this is sound even when it is not a syntactic value.
pub fn check_expr(env: &Env, e: &Expr) -> Result<(Core, Scheme), Vec<Diagnostic>> {
    let mut ck = Checker::new(env);
    ck.current_def = "expr".to_string();
    ck.level = 1;
    let (core, ty) = ck
        .synth(e, None, &AstPath::root("expr"))
        .map_err(|d| vec![d])?;
    ck.level = 0;
    let q = ck.tvs.quantifiable(&ty, 0);
    let scheme = ck.tvs.close_over(&ty, &q);
    let top: Vec<(Ty, SchemeVar)> = q
        .into_iter()
        .map(Ty::Var)
        .zip(scheme.vars.iter().cloned())
        .collect();
    let fin = Finalizer::new(&ck.tvs, &ck.local_schemes, &top);
    let ty = fin.ty(&ty);
    let (core, _) = fin.finish(core);
    Ok((
        core,
        Scheme {
            vars: scheme.vars,
            ty,
        },
    ))
}
