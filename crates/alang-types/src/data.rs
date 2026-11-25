//! Checking batches of `data` declarations.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use alang_syntax::Type as SType;
use alang_syntax::{AstPath, CtorDecl, DataDecl, Diagnostic};

use crate::annot::{Holes, VarKind, annotation, convert_type};
use crate::effects::Labels;
use crate::env::{BUILTIN_TYPES, CtorInfo, DataInfo, Env, TypeInfo};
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
        if env.types.contains_key(&d.name) || env.effect_decls.contains_key(&d.name) {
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
                negative: false,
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
    // Pass 4: negativity (derived, so a stored type gets the same flag when loaded).
    mark_negative(env, &batch);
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

/// The polarities a data type's parameter occurs at in its constructors' fields: (positive,
/// negative).
type Variance = (bool, bool);

/// Built-in type constructors' parameter variances, for the negativity check only. Every one is
/// covariant, mutable or shared cells (`Ref`, `Array`, `Chan`, `Mutex`) included, though a value
/// goes in and comes out: a knot through the heap needs a stored function, and reading one back
/// already has `div` (`Checker::decide_heap_reads`). An arrow inside a cell keeps its own
/// polarity, so `(Ref (-> N Int))` in `N` is still negative.
const BUILTIN_VARIANCE: Variance = (true, false);

/// Calls `on_con(name, negative)` for every type constructor occurring in `t`, and
/// `on_gen(i, negative)` for every `Gen(i)`, where `negative` says the occurrence is left of an
/// arrow an odd number of times. A data type's arguments are walked at the polarities its
/// parameters have (`variances`); a type missing from it counts as invariant.
fn occurrences(
    variances: &BTreeMap<String, Vec<Variance>>,
    t: &Ty,
    negative: bool,
    on: &mut dyn FnMut(Occurrence<'_>, bool),
) {
    match t {
        Ty::Gen(i) => on(Occurrence::Gen(*i), negative),
        Ty::Fun(a, e, r) => {
            occurrences(variances, a, !negative, on);
            occurrences(variances, e, negative, on);
            occurrences(variances, r, negative, on);
        }
        // A user label's arguments flow both ways (an operation takes and returns them), so
        // they count as invariant.
        Ty::Row(_, u, _) => {
            for x in u.iter().flat_map(|u| &u.args) {
                occurrences(variances, x, negative, on);
                occurrences(variances, x, !negative, on);
            }
        }
        Ty::Con(n, xs) => {
            on(Occurrence::Con(n), negative);
            for (i, x) in xs.iter().enumerate() {
                let (pos, neg) = match variances.get(n) {
                    Some(v) => v.get(i).copied().unwrap_or((true, true)),
                    None if BUILTIN_TYPES.iter().any(|(b, _)| b == n) => BUILTIN_VARIANCE,
                    None => (true, true),
                };
                if pos {
                    occurrences(variances, x, negative, on);
                }
                if neg {
                    occurrences(variances, x, !negative, on);
                }
            }
        }
        Ty::Var(_) | Ty::Skolem(..) | Ty::RowGen(_) => {}
    }
}

enum Occurrence<'a> {
    Gen(u32),
    Con(&'a str),
}

/// Whether a constructor is an ordinary one, whose scheme variables are exactly the data
/// type's parameters (so a field's `Gen(i)` is parameter `i`).
fn plain_ctor(c: &CtorInfo, params: usize) -> bool {
    c.scheme.vars.len() == params
        && c.result.len() == params
        && c.result
            .iter()
            .enumerate()
            .all(|(i, r)| *r == Ty::Gen(i as u32))
}

/// Sets `negative` on each of `names` (data types in `env`): a type of its own recursive group
/// (strongly connected component of the field-reference graph) occurs in a negative position in
/// one of its constructors' fields. Occurrences inside another type's arguments count at that
/// type's parameter variances, computed here as a least fixpoint; a GADT's parameters (whose
/// constructors quantify their own variables) and unknown types are invariant.
pub fn mark_negative(env: &mut Env, names: &[String]) {
    // Every data type reachable from `names` through constructor fields.
    let mut reach: Vec<String> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut todo: Vec<String> = names.to_vec();
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) {
            continue;
        }
        let Some(d) = env.data(&n) else { continue };
        reach.push(n.clone());
        for c in &d.ctors {
            for f in &c.fields {
                cons_of(f, &mut |m| {
                    if !seen.contains(m) {
                        todo.push(m.to_string());
                    }
                });
            }
        }
    }

    // Parameter variances, a least fixpoint.
    let mut variances: BTreeMap<String, Vec<Variance>> = reach
        .iter()
        .map(|n| {
            let d = env.data(n).expect("reachable types are data types");
            let gadt = d.ctors.iter().any(|c| !plain_ctor(c, d.params.len()));
            (n.clone(), vec![(gadt, gadt); d.params.len()])
        })
        .collect();
    loop {
        let mut changed = false;
        for n in &reach {
            let d = env.data(n).expect("reachable types are data types");
            let mut v = variances[n].clone();
            for c in d.ctors.iter().filter(|c| plain_ctor(c, d.params.len())) {
                for f in &c.fields {
                    occurrences(&variances, f, false, &mut |o, neg| {
                        if let Occurrence::Gen(i) = o
                            && let Some(slot) = v.get_mut(i as usize)
                        {
                            if neg {
                                slot.1 = true;
                            } else {
                                slot.0 = true;
                            }
                        }
                    });
                }
            }
            if v != variances[n] {
                variances.insert(n.clone(), v);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Recursive groups of the reachable types.
    let deps: Vec<Vec<usize>> = reach
        .iter()
        .map(|n| {
            let mut out = BTreeSet::new();
            for c in &env.data(n).expect("reachable types are data types").ctors {
                for f in &c.fields {
                    cons_of(f, &mut |m| {
                        if let Some(j) = reach.iter().position(|r| r == m) {
                            out.insert(j);
                        }
                    });
                }
            }
            out.into_iter().collect()
        })
        .collect();
    let mut group: Vec<usize> = vec![0; reach.len()];
    for (g, scc) in crate::program::sccs(&deps).into_iter().enumerate() {
        for i in scc {
            group[i] = g;
        }
    }

    for n in names {
        let Some(i) = reach.iter().position(|r| r == n) else {
            continue;
        };
        let d = env.data(n).expect("reachable types are data types");
        let mut negative = false;
        for c in &d.ctors {
            for f in &c.fields {
                occurrences(&variances, f, false, &mut |o, neg| {
                    if let Occurrence::Con(m) = o
                        && neg
                        && reach
                            .iter()
                            .position(|r| r == m)
                            .is_some_and(|j| group[j] == group[i])
                    {
                        negative = true;
                    }
                });
            }
        }
        if let Some(TypeInfo::Data(d)) = env.types.get_mut(n) {
            d.negative = negative;
        }
    }
}

/// Every type constructor name occurring in `t`.
fn cons_of(t: &Ty, on: &mut dyn FnMut(&str)) {
    match t {
        Ty::Con(n, xs) => {
            on(n);
            xs.iter().for_each(|x| cons_of(x, on));
        }
        Ty::Fun(a, e, r) => {
            cons_of(a, on);
            cons_of(e, on);
            cons_of(r, on);
        }
        Ty::Row(_, u, _) => u.iter().flat_map(|u| &u.args).for_each(|x| cons_of(x, on)),
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::RowGen(_) => {}
    }
}
