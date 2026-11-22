//! Checking batches of `data` declarations.

use std::collections::HashSet;

use alang_syntax::{AstPath, CtorDecl, DataDecl, Diagnostic};

use crate::annot::convert_type;
use crate::env::{CtorInfo, DataInfo, Env, TypeInfo};
use crate::ty::{Scheme, SchemeVar, Ty};
use crate::unify::ConInfo;

/// Checks a batch of possibly mutually recursive declarations and adds them to `env`, returning
/// every error found. A declaration that has errors is still registered (minus its bad
/// constructors), so later references to it don't cascade into "unknown type" errors.
///
/// Mutates `env` even when it returns errors; a caller that needs all-or-nothing behavior must
/// check against a clone of `env`.
pub fn check_data_batch(env: &mut Env, decls: &[DataDecl]) -> Vec<Diagnostic> {
    let mut errs = Vec::new();

    // Pass 1: names and arities, so declarations in the batch can refer to each other.
    let mut accepted: Vec<&DataDecl> = Vec::new();
    for d in decls {
        let path = AstPath::root(d.name.clone());
        if env.types.contains_key(&d.name) {
            errs.push(
                Diagnostic::new(
                    "resolve.duplicate_type",
                    format!("type `{}` is already defined", d.name),
                )
                .at_path(&path),
            );
            continue;
        }
        let mut seen = HashSet::new();
        for (i, p) in d.params.iter().enumerate() {
            if !seen.insert(p) {
                errs.push(
                    Diagnostic::new(
                        "resolve.duplicate_type_var",
                        format!("type parameter `{p}` is declared twice"),
                    )
                    .at_path(&path.param(i)),
                );
            }
        }
        env.types.insert(
            d.name.clone(),
            TypeInfo::Data(DataInfo {
                name: d.name.clone(),
                params: d.params.clone(),
                ctors: vec![],
                first_order: true,
            }),
        );
        accepted.push(d);
    }

    // Pass 2: constructors.
    for d in &accepted {
        let path = AstPath::root(d.name.clone());
        let result = Ty::Con(
            d.name.clone(),
            (0..d.params.len() as u32).map(Ty::Gen).collect(),
        );
        let scheme_vars: Vec<SchemeVar> = d
            .params
            .iter()
            .map(|p| SchemeVar {
                name: p.clone(),
                first_order: false,
            })
            .collect();
        let lookup = |n: &str| {
            d.params
                .iter()
                .position(|p| p == n)
                .map(|i| Ty::Gen(i as u32))
        };
        let mut ctors = Vec::new();
        for (i, c) in d.ctors.iter().enumerate() {
            let cpath = path.ctor(i);
            let (name, fields) = match c {
                CtorDecl::Plain { name, fields } => (name, fields),
                CtorDecl::Gadt { name, .. } => {
                    errs.push(
                        Diagnostic::new(
                            "type.unsupported",
                            format!("GADT constructor `{name}` is not supported yet"),
                        )
                        .at_path(&cpath),
                    );
                    continue;
                }
            };
            if env.ctors.contains_key(name) {
                errs.push(
                    Diagnostic::new(
                        "resolve.duplicate_ctor",
                        format!("constructor `{name}` is already defined"),
                    )
                    .at_path(&cpath),
                );
                continue;
            }
            let mut tys = Vec::new();
            let mut ok = true;
            for (j, f) in fields.iter().enumerate() {
                match convert_type(env, f, &lookup, &cpath.field(j)) {
                    Ok(t) => tys.push(t),
                    Err(e) => {
                        errs.push(e);
                        ok = false;
                    }
                }
            }
            if !ok {
                continue;
            }
            let index = ctors.len();
            env.ctors.insert(name.clone(), (d.name.clone(), index));
            ctors.push(CtorInfo {
                name: name.clone(),
                type_name: d.name.clone(),
                index,
                scheme: Scheme {
                    vars: scheme_vars.clone(),
                    ty: Ty::fun_n(tys.clone(), result.clone()),
                },
                fields: tys,
            });
        }
        if let Some(TypeInfo::Data(info)) = env.types.get_mut(&d.name) {
            info.ctors = ctors;
        }
    }

    // Pass 3: first-order-ness, as a greatest fixpoint over the batch.
    let batch: Vec<String> = accepted.iter().map(|d| d.name.clone()).collect();
    compute_first_order(env, &batch);
    errs
}

fn compute_first_order(env: &mut Env, batch: &[String]) {
    loop {
        let mut changed = false;
        for name in batch {
            let still_fo = match env.data(name) {
                Some(d) if d.first_order => d
                    .ctors
                    .iter()
                    .all(|c| c.fields.iter().all(|f| field_first_order(env, f))),
                _ => continue,
            };
            if !still_fo {
                if let Some(TypeInfo::Data(d)) = env.types.get_mut(name) {
                    d.first_order = false;
                }
                changed = true;
            }
        }
        if !changed {
            return;
        }
    }
}

/// Whether a field type contains no function, with data parameters assumed first-order.
fn field_first_order(env: &Env, t: &Ty) -> bool {
    match t {
        Ty::Fun(..) => false,
        Ty::Con(n, xs) => env.con_first_order(n) && xs.iter().all(|x| field_first_order(env, x)),
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) => true,
    }
}
