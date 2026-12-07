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
        HCore::LetRec { binds, body } => {
            let d = depth + binds.len() as u32;
            binds.iter().for_each(|b| go(&b.value, d, out));
            go(body, d, out);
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
        HCore::Op { .. } | HCore::Hole { .. } => {}
        // Clauses and the return clause are lambda chains, which count their binders.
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
    use alang_store::{HRecBind, HTy};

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

    #[test]
    fn a_letrec_binds_its_members_in_every_value_and_the_body() {
        // letrec f = λ. (f (g o0)), g = λ. o1 in (f o2): inside f's λ, 0 = x, 1 = g, 2 = f and
        // outer o0 is 3; in g's λ, outer o1 is 4; in the body, 0 = g, 1 = f and outer o2 is 4.
        let rec = |v| HRecBind {
            tparams: vec![],
            ty: HTy::Gen(0),
            value: v,
        };
        let e = HCore::LetRec {
            binds: vec![
                rec(lam(HCore::App(
                    Box::new(var(2)),
                    Box::new(HCore::App(Box::new(var(1)), Box::new(var(3)))),
                ))),
                rec(lam(var(4))),
            ],
            body: Box::new(HCore::App(Box::new(var(1)), Box::new(var(4)))),
        };
        assert_eq!(free_vars(&e).into_iter().collect::<Vec<_>>(), [0, 1, 2]);
    }
}
