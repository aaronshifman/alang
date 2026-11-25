//! Checking batches of `data` declarations.

use std::collections::HashSet;

use alang_syntax::Type as SType;
use alang_syntax::{AstPath, CtorDecl, DataDecl, Diagnostic};

use crate::annot::{Holes, VarKind, annotation, convert_type};
use crate::effects::Labels;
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
                sendable: false,
            })
            .collect();
        // Data types have no row parameters: a row variable in a field is unbound.
        let lookup = |n: &str, k: VarKind| match k {
            VarKind::Type => d
                .params
                .iter()
                .position(|p| p == n)
                .map(|i| Ty::Gen(i as u32)),
            VarKind::Row => None,
        };
        let mut ctors = Vec::new();
        for (i, c) in d.ctors.iter().enumerate() {
            let cpath = path.ctor(i);
            let name = match c {
                CtorDecl::Plain { name, .. } | CtorDecl::Gadt { name, .. } => name,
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
            let (fields, result_args, scheme) = match c {
                CtorDecl::Plain { fields, .. } => {
                    let mut tys = Vec::new();
                    let mut ok = true;
                    for (j, f) in fields.iter().enumerate() {
                        // A field's arrow written without `!` may have any built-in effect
                        // (A5): data types have no row parameters.
                        let mut hole = || Ty::closed_row(Labels::ALL);
                        match convert_type(env, f, &lookup, &mut hole, &cpath.field(j)) {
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
                    let scheme = Scheme {
                        vars: scheme_vars.clone(),
                        rows: 0,
                        ty: Ty::fun_n(tys.clone(), result.clone()),
                    };
                    (
                        tys,
                        (0..d.params.len() as u32).map(Ty::Gen).collect::<Vec<_>>(),
                        scheme,
                    )
                }
                CtorDecl::Gadt { sig, .. } => {
                    let spath = cpath.sig();
                    if let Some(e) = ctor_arrow_effect(sig, &spath) {
                        errs.push(e);
                        continue;
                    }
                    let s = match annotation(env, sig, &spath, Holes::Closed(Labels::ALL)) {
                        Ok(a) if a.rows.iter().any(Option::is_some) => {
                            errs.push(
                                Diagnostic::new(
                                    "type.kind_mismatch",
                                    "data constructors cannot be effect-polymorphic",
                                )
                                .at_path(&spath),
                            );
                            continue;
                        }
                        Ok(a) => a.scheme,
                        Err(e) => {
                            errs.push(e);
                            continue;
                        }
                    };
                    let mut fields = Vec::new();
                    let mut cur = s.ty.clone();
                    while let Ty::Fun(a, _, r) = cur {
                        fields.push(*a);
                        cur = *r;
                    }
                    match cur {
                        Ty::Con(n, args) if n == d.name && args.len() == d.params.len() => {
                            // The constructor's own arrows are pure (building a value runs
                            // nothing), as for a plain constructor; only fields keep `ALL`.
                            let ty = Ty::fun_n(fields.clone(), Ty::Con(n, args.clone()));
                            (fields, args, Scheme { ty, ..s })
                        }
                        _ => {
                            errs.push(
                                Diagnostic::new(
                                    "type.gadt_bad_result",
                                    format!("constructor `{name}` must construct a `{}`", d.name),
                                )
                                .at_path(&spath)
                                .hint(format!(
                                    "the signature's final result must be `{}` applied to {} type argument(s)",
                                    d.name,
                                    d.params.len()
                                )),
                            );
                            continue;
                        }
                    }
                }
            };
            let index = ctors.len();
            env.ctors.insert(name.clone(), (d.name.clone(), index));
            ctors.push(CtorInfo {
                name: name.clone(),
                type_name: d.name.clone(),
                index,
                fields,
                result: result_args,
                scheme,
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
                Some(d) if d.first_order => d.ctors.iter().all(|c| {
                    !c.existentials().contains(&true)
                        && c.fields.iter().all(|f| field_first_order(env, f))
                }),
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
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::Row(..) | Ty::RowGen(_) => true,
    }
}

/// A `!` on a GADT constructor signature's own arrows (building a value runs nothing, so
/// they are pure). Fields that are function types keep their rows (A5).
fn ctor_arrow_effect(sig: &SType, path: &AstPath) -> Option<Diagnostic> {
    let (mut t, mut path) = (sig, path.clone());
    while let SType::Forall(_, inner) = t {
        t = inner;
        path = path.body();
    }
    while let SType::Fun(_, res) = t {
        path = path.result();
        if let SType::Eff(..) = &**res {
            return Some(
                Diagnostic::new(
                    "type.misplaced_effect",
                    "a data constructor's arrows cannot have an effect row: building a value \
                     runs nothing",
                )
                .at_path(&path)
                .hint("drop the (! ...) around the constructor's result"),
            );
        }
        t = res;
    }
    None
}
