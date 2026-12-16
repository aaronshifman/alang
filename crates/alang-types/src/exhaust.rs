//! Exhaustiveness and redundancy of `match` arms: Maranget's usefulness algorithm.

use alang_syntax::{AstPath, Diagnostic, Lit, Pattern};

use crate::core::CPat;
use crate::env::Env;
use crate::ty::{TvId, Ty, subst_gen};

/// A pattern reduced to what matters for coverage.
#[derive(Debug, Clone)]
enum P {
    Wild,
    Ctor(usize, Vec<P>),
    Lit(Lit),
}

#[derive(Debug, Clone)]
enum Head {
    Ctor(usize, usize),
    Lit(Lit),
}

/// A value shape not matched by any arm.
#[derive(Debug, Clone)]
enum Wit {
    Wild,
    /// Constructor index, name, fields.
    Ctor(usize, String, Vec<Wit>),
    Lit(Lit),
}

/// The most hole arms a `type.non_exhaustive` repair adds; past that it carries none.
const MAX_FIX_ARMS: usize = 16;

type Row = Vec<P>;

/// Checks one `match`: each arm must be useful after the arms before it (`type.redundant_arm`),
/// and together they must cover every value (`type.non_exhaustive`). `scrut_ty` must be zonked.
///
/// Known v1 limitation (GADTs): whether a constructor is possible is decided per constructor,
/// from its column's type alone. No equations are tracked across columns, or between repeated
/// variables of a result type. So a reported missing pattern may itself be impossible to write
/// (pattern typing would reject it); in that case the user has to add a `_` arm. For the same
/// reason a match whose missing arms name a constructor of a refining (GADT) type carries no
/// `AddArms` repair: an arm the fix adds might not type.
///
/// Precondition: every column holding a constructor or literal pattern has a concrete, zonked
/// type (a `Ty::Con`), which pattern typing guarantees by unifying the pattern with its column.
pub(crate) fn check_match(
    env: &Env,
    scrut_ty: &Ty,
    pats: &[CPat],
    path: &AstPath,
) -> Result<(), Diagnostic> {
    let tys = vec![scrut_ty.clone()];
    let mut rows: Vec<Row> = Vec::new();
    for (i, p) in pats.iter().enumerate() {
        let q = vec![simplify(p)];
        if !useful(env, &rows, &q, &tys) {
            return Err(Diagnostic::new(
                "type.redundant_arm",
                "this arm can never match: earlier arms already cover it",
            )
            .at_path(&path.arm(i)));
        }
        rows.push(q);
    }
    if let Some(w) = missing(env, &rows, &tys) {
        let text = wit_pattern(&w[0]).to_sexpr().to_string();
        let d = Diagnostic::new(
            "type.non_exhaustive",
            format!("this match does not cover {text}"),
        )
        .at_path(path)
        .hint(format!("add an arm for {text}, or a final `_` arm"));
        return Err(match missing_arms(env, rows, &tys, &w[0], text) {
            Some(arms) => d.repair(alang_syntax::Repair::AddArms(arms)),
            None => d,
        });
    }
    Ok(())
}

/// The patterns of arms that, appended to `rows`, make the match exhaustive: `first` (printed
/// as `text`), then a witness of each gap left after adding the ones before. `None` past
/// `MAX_FIX_ARMS`.
fn missing_arms(
    env: &Env,
    mut rows: Vec<Row>,
    tys: &[Ty],
    first: &Wit,
    text: String,
) -> Option<Vec<String>> {
    if refining(env, first) {
        return None;
    }
    let mut arms = vec![text];
    rows.push(vec![wit_row(first)]);
    while let Some(w) = missing(env, &rows, tys) {
        if arms.len() == MAX_FIX_ARMS || refining(env, &w[0]) {
            return None;
        }
        arms.push(wit_pattern(&w[0]).to_sexpr().to_string());
        rows.push(vec![wit_row(&w[0])]);
    }
    Some(arms)
}

/// Whether `w` names a constructor of a type with a refining constructor (one whose result
/// arguments are not distinct parameters), or one the env doesn't know: such a witness may be
/// impossible to write (see `check_match`).
fn refining(env: &Env, w: &Wit) -> bool {
    match w {
        Wit::Wild | Wit::Lit(_) => false,
        Wit::Ctor(_, n, ws) => {
            let Some(d) = env.ctor(n).and_then(|c| env.data(&c.type_name)) else {
                return true;
            };
            let plain = |c: &crate::env::CtorInfo| {
                let mut seen = Vec::new();
                c.result.iter().all(|t| match t {
                    Ty::Gen(i) if !seen.contains(&(false, *i)) => {
                        seen.push((false, *i));
                        true
                    }
                    Ty::RowGen(j) if !seen.contains(&(true, *j)) => {
                        seen.push((true, *j));
                        true
                    }
                    _ => false,
                })
            };
            !d.ctors.iter().all(plain) || ws.iter().any(|w| refining(env, w))
        }
    }
}

/// A witness as a row pattern: the arm that matches exactly it.
fn wit_row(w: &Wit) -> P {
    match w {
        Wit::Wild => P::Wild,
        Wit::Lit(l) => P::Lit(l.clone()),
        Wit::Ctor(i, _, ws) => P::Ctor(*i, ws.iter().map(wit_row).collect()),
    }
}

fn simplify(p: &CPat) -> P {
    match p {
        CPat::Wild | CPat::Bind(_) => P::Wild,
        CPat::Lit(l) => P::Lit(l.clone()),
        CPat::Ctor { index, fields, .. } => P::Ctor(*index, fields.iter().map(simplify).collect()),
    }
}

fn wit_pattern(w: &Wit) -> Pattern {
    match w {
        Wit::Wild => Pattern::Wild,
        Wit::Lit(l) => Pattern::Lit(l.clone()),
        Wit::Ctor(_, n, ws) => Pattern::Ctor(n.clone(), ws.iter().map(wit_pattern).collect()),
    }
}

/// A column type the analysis knows nothing about (an unmatched existential): never complete.
/// It is a placeholder local to this module: it must never reach `Tvs`, which has no slot for it.
fn unknown() -> Ty {
    Ty::Var(TvId(u32::MAX))
}

/// Field types of constructor `index` for a column of type `ty`, or `None` if that constructor
/// cannot produce a value of `ty` (a GADT constructor whose result type does not match).
/// Variables and skolems in `ty` match anything. Precondition: `ty` is zonked.
fn ctor_fields(env: &Env, ty: &Ty, index: usize) -> Option<Vec<Ty>> {
    let Ty::Con(n, args) = ty else {
        return None;
    };
    let ci = env.data(n)?.ctors.get(index)?;
    let mut sub: Vec<Option<Ty>> = vec![None; ci.scheme.vars.len()];
    for (p, t) in ci.result.iter().zip(args) {
        if !match_ty(p, t, &mut sub) {
            return None;
        }
    }
    let inst: Vec<Ty> = sub.into_iter().map(|s| s.unwrap_or_else(unknown)).collect();
    Some(ci.fields.iter().map(|f| subst_gen(f, &inst)).collect())
}

/// Matches a constructor's result argument `p` (over `Gen`) against a column type argument `t`.
fn match_ty(p: &Ty, t: &Ty, sub: &mut [Option<Ty>]) -> bool {
    match (p, t) {
        (Ty::Gen(i), _) => match &sub[*i as usize] {
            Some(bound) => compatible(bound, t),
            None => {
                sub[*i as usize] = Some(t.clone());
                true
            }
        },
        (_, Ty::Var(_) | Ty::Skolem(..)) => true,
        // A row argument (H10): rows never decide which constructors can occur.
        (Ty::Row(..) | Ty::RowGen(_), _) => true,
        (Ty::Con(n, ps), Ty::Con(m, ts)) => {
            n == m && ps.len() == ts.len() && ps.iter().zip(ts).all(|(p, t)| match_ty(p, t, sub))
        }
        (Ty::Fun(a, _, r), Ty::Fun(b, _, s)) => match_ty(a, b, sub) && match_ty(r, s, sub),
        _ => false,
    }
}

/// Whether two column types could be equal, treating variables and skolems as unknown.
fn compatible(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Var(_) | Ty::Skolem(..), _) | (_, Ty::Var(_) | Ty::Skolem(..)) => true,
        (Ty::Row(..), _) | (_, Ty::Row(..)) => true,
        (Ty::Con(n, xs), Ty::Con(m, ys)) => {
            n == m && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| compatible(x, y))
        }
        (Ty::Fun(a1, _, r1), Ty::Fun(a2, _, r2)) => compatible(a1, a2) && compatible(r1, r2),
        _ => false,
    }
}

fn ctor_name(env: &Env, ty: &Ty, index: usize) -> String {
    match ty {
        Ty::Con(n, _) => env
            .data(n)
            .map(|d| d.ctors[index].name.clone())
            .unwrap_or_default(),
        _ => String::new(),
    }
}

/// Every head of `ty`, if its value set is finite and non-empty.
fn all_heads(env: &Env, ty: &Ty) -> Option<Vec<Head>> {
    match ty {
        Ty::Con(n, _) => {
            if let Some(d) = env.data(n) {
                let heads: Vec<Head> = d
                    .ctors
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| ctor_fields(env, ty, *i).is_some())
                    .map(|(i, c)| Head::Ctor(i, c.fields.len()))
                    .collect();
                return (!heads.is_empty()).then_some(heads);
            }
            match n.as_str() {
                "Bool" => Some(vec![
                    Head::Lit(Lit::Bool(true)),
                    Head::Lit(Lit::Bool(false)),
                ]),
                "Unit" => Some(vec![Head::Lit(Lit::Unit)]),
                _ => None,
            }
        }
        _ => None,
    }
}

fn head_present(rows: &[Row], h: &Head) -> bool {
    rows.iter().any(|r| match (&r[0], h) {
        (P::Ctor(i, _), Head::Ctor(j, _)) => i == j,
        (P::Lit(a), Head::Lit(b)) => a == b,
        _ => false,
    })
}

/// All heads of `ty`, if every one of them appears in the first column.
fn complete_heads(env: &Env, rows: &[Row], ty: &Ty) -> Option<Vec<Head>> {
    let heads = all_heads(env, ty)?;
    heads.iter().all(|h| head_present(rows, h)).then_some(heads)
}

fn specialize(rows: &[Row], h: &Head) -> Vec<Row> {
    rows.iter()
        .filter_map(|r| {
            let rest = &r[1..];
            match (&r[0], h) {
                (P::Ctor(i, fields), Head::Ctor(j, _)) if i == j => {
                    Some(fields.iter().cloned().chain(rest.iter().cloned()).collect())
                }
                (P::Lit(a), Head::Lit(b)) if a == b => Some(rest.to_vec()),
                (P::Wild, Head::Ctor(_, arity)) => Some(
                    std::iter::repeat_n(P::Wild, *arity)
                        .chain(rest.iter().cloned())
                        .collect(),
                ),
                (P::Wild, Head::Lit(_)) => Some(rest.to_vec()),
                _ => None,
            }
        })
        .collect()
}

fn default_rows(rows: &[Row]) -> Vec<Row> {
    rows.iter()
        .filter(|r| matches!(r[0], P::Wild))
        .map(|r| r[1..].to_vec())
        .collect()
}

/// Column types after specializing the first column by `h`.
fn specialized_tys(env: &Env, tys: &[Ty], h: &Head) -> Vec<Ty> {
    let mut out = match h {
        Head::Ctor(i, arity) => {
            ctor_fields(env, &tys[0], *i).unwrap_or_else(|| vec![unknown(); *arity])
        }
        Head::Lit(_) => vec![],
    };
    out.extend_from_slice(&tys[1..]);
    out
}

/// Whether some value matches `q` but no row of `rows`.
fn useful(env: &Env, rows: &[Row], q: &[P], tys: &[Ty]) -> bool {
    if q.is_empty() {
        return rows.is_empty();
    }
    let head = match &q[0] {
        P::Ctor(i, fields) => Some((Head::Ctor(*i, fields.len()), fields.clone())),
        P::Lit(l) => Some((Head::Lit(l.clone()), vec![])),
        P::Wild => None,
    };
    match head {
        Some((h, fields)) => {
            let q2: Vec<P> = fields.into_iter().chain(q[1..].iter().cloned()).collect();
            useful(
                env,
                &specialize(rows, &h),
                &q2,
                &specialized_tys(env, tys, &h),
            )
        }
        None => match complete_heads(env, rows, &tys[0]) {
            Some(heads) => heads.iter().any(|h| {
                let arity = match h {
                    Head::Ctor(_, a) => *a,
                    Head::Lit(_) => 0,
                };
                let q2: Vec<P> = std::iter::repeat_n(P::Wild, arity)
                    .chain(q[1..].iter().cloned())
                    .collect();
                useful(
                    env,
                    &specialize(rows, h),
                    &q2,
                    &specialized_tys(env, tys, h),
                )
            }),
            None => useful(env, &default_rows(rows), &q[1..], &tys[1..]),
        },
    }
}

/// A list of values, one per column, that no row matches; `None` if the rows are exhaustive.
fn missing(env: &Env, rows: &[Row], tys: &[Ty]) -> Option<Vec<Wit>> {
    if tys.is_empty() {
        return rows.is_empty().then(Vec::new);
    }
    if let Some(heads) = complete_heads(env, rows, &tys[0]) {
        for h in &heads {
            if let Some(mut w) = missing(env, &specialize(rows, h), &specialized_tys(env, tys, h)) {
                let first = match h {
                    Head::Ctor(i, arity) => {
                        debug_assert!(w.len() >= *arity);
                        let rest = w.split_off(*arity);
                        let fields = std::mem::replace(&mut w, rest);
                        Wit::Ctor(*i, ctor_name(env, &tys[0], *i), fields)
                    }
                    Head::Lit(l) => Wit::Lit(l.clone()),
                };
                w.insert(0, first);
                return Some(w);
            }
        }
        return None;
    }
    let mut w = missing(env, &default_rows(rows), &tys[1..])?;
    let any_head = rows.iter().any(|r| !matches!(r[0], P::Wild));
    let first = match all_heads(env, &tys[0]) {
        Some(heads) if any_head => match heads.into_iter().find(|h| !head_present(rows, h)) {
            Some(Head::Ctor(i, arity)) => {
                Wit::Ctor(i, ctor_name(env, &tys[0], i), vec![Wit::Wild; arity])
            }
            Some(Head::Lit(l)) => Wit::Lit(l),
            None => Wit::Wild,
        },
        _ => Wit::Wild,
    };
    w.insert(0, first);
    Some(w)
}
