//! Free de Bruijn variables of hashed-IR expressions.

use std::collections::BTreeSet;

use alang_store::{HCore, HPat};

/// The free variables of `e`, as de Bruijn indices relative to `e`'s own context.
pub(crate) fn free_vars(e: &HCore) -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    go(e, 0, &mut out);
    out
}

fn go(e: &HCore, depth: u32, out: &mut BTreeSet<u32>) {
    match e {
        HCore::Var { index, .. } => {
            if *index >= depth {
                out.insert(index - depth);
            }
        }
        HCore::Lam { body, .. } => go(body, depth + 1, out),
        HCore::Let { value, body, .. } => {
            go(value, depth, out);
            go(body, depth + 1, out);
        }
        HCore::Match { scrut, arms, .. } => {
            go(scrut, depth, out);
            for (p, b) in arms {
                go(b, depth + binders(p), out);
            }
        }
        HCore::Ctor { args, .. } => args.iter().for_each(|a| go(a, depth, out)),
        HCore::App(f, a) => {
            go(f, depth, out);
            go(a, depth, out);
        }
        HCore::If(a, b, c) => {
            go(a, depth, out);
            go(b, depth, out);
            go(c, depth, out);
        }
        HCore::Quote(x) | HCore::Splice(x) => go(x, depth, out),
        HCore::Lit(_) | HCore::Ref { .. } | HCore::Builtin { .. } => {}
        // V7 Phase B
        HCore::Op { .. } => {}
        // V7 Phase B: clauses and the return clause are lambda chains, which count their binders.
        HCore::Handle {
            body, clauses, ret, ..
        } => {
            go(body, depth, out);
            clauses
                .iter()
                .chain(ret.as_deref())
                .for_each(|c| go(c, depth, out));
        }
    }
}

/// How many variables a pattern binds.
pub(crate) fn binders(p: &HPat) -> u32 {
    match p {
        HPat::Bind => 1,
        HPat::Ctor { fields, .. } => fields.iter().map(binders).sum(),
        HPat::Wild | HPat::Lit(_) => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alang_store::HTy;

    fn var(i: u32) -> HCore {
        HCore::Var {
            index: i,
            inst: vec![],
        }
    }

    fn lam(b: HCore) -> HCore {
        HCore::Lam {
            param_ty: HTy::Gen(0),
            body: Box::new(b),
        }
    }

    #[test]
    fn counts_only_variables_bound_outside() {
        // λ. (v0 v1 v3): inside the lambda, 0 is its own parameter; 1 and 3 are outer 0 and 2.
        let e = lam(HCore::App(
            Box::new(HCore::App(Box::new(var(0)), Box::new(var(1)))),
            Box::new(var(3)),
        ));
        assert_eq!(free_vars(&e).into_iter().collect::<Vec<_>>(), [0, 2]);
    }
}
