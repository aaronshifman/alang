//! Surface types (annotations, constructor fields) → internal types.

use alang_syntax::{AstPath, Diagnostic, Type as SType};

use crate::env::Env;
use crate::suggest::suggest;
use crate::ty::{Scheme, SchemeVar, Ty};

/// Converts a `forall`-free surface type. `lookup_var` resolves type variable names.
pub fn convert_type(
    env: &Env,
    t: &SType,
    lookup_var: &dyn Fn(&str) -> Option<Ty>,
    path: &AstPath,
) -> Result<Ty, Diagnostic> {
    match t {
        SType::Var(n) => lookup_var(n).ok_or_else(|| {
            Diagnostic::new(
                "type.unbound_type_var",
                format!("type variable `{n}` is not in scope"),
            )
            .at_path(path)
            .hint(format!(
                "declare it as a data parameter or with (forall ({n}) ...) at the top of the \
                     definition's type"
            ))
        }),
        SType::Con(n, args) => {
            let Some(info) = env.types.get(n) else {
                let d = Diagnostic::new("resolve.unknown_type", format!("unknown type `{n}`"))
                    .at_path(path);
                return Err(match suggest(n, env.types.keys().map(String::as_str)) {
                    Some(s) => d.hint(format!("did you mean `{s}`?")),
                    None => d,
                });
            };
            if info.arity() != args.len() {
                return Err(Diagnostic::new(
                    "type.kind_mismatch",
                    format!(
                        "`{n}` takes {} type argument(s), got {}",
                        info.arity(),
                        args.len()
                    ),
                )
                .at_path(path)
                .expected(info.arity().to_string())
                .actual(args.len().to_string()));
            }
            let args = args
                .iter()
                .enumerate()
                .map(|(i, a)| convert_type(env, a, lookup_var, &path.arg(i)))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Ty::Con(n.clone(), args))
        }
        SType::Fun(args, res) => {
            let args = if args.is_empty() {
                vec![Ty::unit()]
            } else {
                args.iter()
                    .enumerate()
                    .map(|(i, a)| convert_type(env, a, lookup_var, &path.arg(i)))
                    .collect::<Result<Vec<_>, _>>()?
            };
            let res = convert_type(env, res, lookup_var, &path.result())?;
            Ok(Ty::fun_n(args, res))
        }
        SType::Forall(..) => Err(Diagnostic::new(
            "type.higher_rank",
            "`forall` is only allowed at the top of a definition's type",
        )
        .at_path(path)
        .hint("move the quantifier outward: (forall (a ...) TYPE)")),
        SType::Eff(..) => Err(Diagnostic::new(
            "type.misplaced_effect",
            "effect rows are not supported here yet",
        )
        .at_path(path)),
    }
}

/// A `def` annotation: leading (possibly nested) `forall`s, flattened, then a `forall`-free type.
/// First-order flags start false; inference sets them.
pub fn annotation_scheme(env: &Env, t: &SType, path: &AstPath) -> Result<Scheme, Diagnostic> {
    let mut names: Vec<String> = Vec::new();
    // Where each variable was declared (the `forall`'s path and its position in that list).
    let mut decls: Vec<(AstPath, usize)> = Vec::new();
    let mut body = t;
    let mut body_path = path.clone();
    while let SType::Forall(vs, inner) = body {
        for (i, v) in vs.iter().enumerate() {
            if names.contains(v) {
                return Err(Diagnostic::new(
                    "resolve.duplicate_type_var",
                    format!("type variable `{v}` is bound twice"),
                )
                .at_path(&body_path.var(i)));
            }
            names.push(v.clone());
            decls.push((body_path.clone(), i));
        }
        body = inner;
        body_path = body_path.body();
    }
    let lookup = |n: &str| names.iter().position(|m| m == n).map(|i| Ty::Gen(i as u32));
    let ty = convert_type(env, body, &lookup, &body_path)?;
    // Normalize: the scheme's variables are exactly those used, in first-occurrence order, so
    // quantifier order and spelling never affect a definition's identity.
    let mut order: Vec<u32> = Vec::new();
    first_occurrences(&ty, &mut order);
    if let Some(unused) = (0..names.len()).find(|i| !order.contains(&(*i as u32))) {
        let (p, i) = &decls[unused];
        return Err(Diagnostic::new(
            "type.unused_type_var",
            format!(
                "type variable `{}` is declared but never used",
                names[unused]
            ),
        )
        .at_path(&p.var(*i))
        .hint("remove it from the forall"));
    }
    let mut renumber = vec![0u32; names.len()];
    for (new, old) in order.iter().enumerate() {
        renumber[*old as usize] = new as u32;
    }
    Ok(Scheme {
        vars: order
            .iter()
            .map(|old| SchemeVar {
                name: names[*old as usize].clone(),
                first_order: false,
                sendable: false,
            })
            .collect(),
        rows: 0,
        ty: renumber_gens(&ty, &renumber),
    })
}

/// `Gen` indices in order of first occurrence (same traversal as `Tvs::free_vars`).
fn first_occurrences(t: &Ty, out: &mut Vec<u32>) {
    match t {
        Ty::Gen(i) => {
            if !out.contains(i) {
                out.push(*i);
            }
        }
        Ty::Con(_, args) => args.iter().for_each(|a| first_occurrences(a, out)),
        Ty::Fun(a, e, r) => {
            first_occurrences(a, out);
            first_occurrences(e, out);
            first_occurrences(r, out);
        }
        Ty::Row(_, Some(tail)) => first_occurrences(tail, out),
        Ty::Var(_) | Ty::Skolem(..) | Ty::Row(_, None) | Ty::RowGen(_) => {}
    }
}

fn renumber_gens(t: &Ty, map: &[u32]) -> Ty {
    match t {
        Ty::Gen(i) => Ty::Gen(map[*i as usize]),
        Ty::Con(n, args) => Ty::Con(
            n.clone(),
            args.iter().map(|a| renumber_gens(a, map)).collect(),
        ),
        Ty::Fun(a, e, r) => Ty::arrow(
            renumber_gens(a, map),
            renumber_gens(e, map),
            renumber_gens(r, map),
        ),
        Ty::Row(l, None) => Ty::Row(*l, None),
        Ty::Row(l, Some(tail)) => Ty::open_row(*l, renumber_gens(tail, map)),
        Ty::Var(_) | Ty::Skolem(..) | Ty::RowGen(_) => t.clone(),
    }
}
