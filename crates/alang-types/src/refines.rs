//! `(refines NAME F M [via ABS] [when INV])` (refines spec §3), elaborated to the property
//! `(fn (x1 … xn) (eq (abs? (F x1 … xn)) (M (abs? x1) … (abs? xn))))`, where `abs?` applies ABS
//! at mapped positions, wrapped as `(if PRE BODY true)` with `when`. That is V1's conditional
//! property shape, so discards and rare-precondition warnings apply unchanged.

use alang_syntax::{AstPath, Diagnostic, Expr, Lit, RefinesDecl};

use crate::env::Env;
use crate::program::{CheckedDef, check_expr_at};
use crate::ty::{Tvs, Ty};

/// A position of F and M: an argument (0-based) or the result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Position {
    Arg(usize),
    Result,
}

impl std::fmt::Display for Position {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Position::Arg(i) => write!(f, "argument {}", i + 1),
            Position::Result => write!(f, "result"),
        }
    }
}

/// An elaborated `refines`: its property, checked, and the positions ABS maps.
#[derive(Debug, Clone)]
pub struct Refined {
    pub checked: CheckedDef,
    pub mapped: Vec<Position>,
    /// The property expression `checked` was checked from.
    pub expr: Expr,
}

/// The type of the term `name`, instantiated in `tvs`; for an unknown name, the checker's own
/// diagnostic (with its suggestions).
pub(crate) fn term_type(
    env: &Env,
    tvs: &mut Tvs,
    name: &str,
    root: &str,
) -> Result<Ty, Vec<Diagnostic>> {
    let Some(scheme) = env.globals.get(name).or_else(|| env.builtins.get(name)) else {
        return Err(
            match check_expr_at(env, &Expr::Var(name.to_string()), root) {
                Err(ds) => ds,
                Ok(_) => vec![
                    Diagnostic::new(
                        "internal",
                        format!("`{name}` checks but is neither a definition nor a built-in"),
                    )
                    .at_path(&AstPath::root(root)),
                ],
            },
        );
    };
    Ok(tvs.instantiate(scheme, 1).0)
}

/// `t`'s argument types and its final result, peeling every arrow.
pub(crate) fn peel(tvs: &Tvs, t: &Ty) -> (Vec<Ty>, Ty) {
    let mut args = Vec::new();
    let mut cur = tvs.zonk(t);
    while let Ty::Fun(a, _, r) = cur {
        args.push(*a);
        cur = *r;
    }
    (args, cur)
}

/// Unifies `a` with `b` in a copy of `tvs`, keeping the copy only on success.
fn try_unify(env: &Env, tvs: &mut Tvs, pairs: &[(&Ty, &Ty)]) -> bool {
    let mut trial = tvs.clone();
    if pairs.iter().all(|(a, b)| trial.unify(env, a, b).is_ok()) {
        *tvs = trial;
        true
    } else {
        false
    }
}

/// A fresh instance of the unary function `name` (ABS or INV), as `(arg, result)`, or `None` if
/// its type is not `(-> A R)`.
fn unary(
    env: &Env,
    tvs: &mut Tvs,
    name: &str,
    root: &str,
) -> Result<Option<(Ty, Ty)>, Vec<Diagnostic>> {
    let t = term_type(env, tvs, name, root)?;
    let (a, r) = (tvs.fresh(1), tvs.fresh(1));
    Ok(try_unify(env, tvs, &[(&t, &Ty::fun(a.clone(), r.clone()))]).then_some((a, r)))
}

fn shape_error(r: &RefinesDecl, what: &str, name: &str, want: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "type.mismatch",
        format!("`{what}` takes a function {want}, but `{name}` is not one"),
    )
    .at_path(path)
    .expected(want.to_string())
    .hint(format!(
        "in (refines {} F M via ABS when INV), ABS maps F's representation to M's, and INV says which representations are valid",
        r.name
    ))
}

/// Elaborates `r` against `env` and checks the result. Every diagnostic is reported at the
/// path `NAME`: the agent wrote the `refines` form, not the elaborated property.
pub fn elaborate_refines(env: &Env, r: &RefinesDecl) -> Result<Refined, Vec<Diagnostic>> {
    let root = r.name.as_str();
    let path = AstPath::root(r.name.clone());
    let mut tvs = Tvs::new();
    let f = term_type(env, &mut tvs, &r.imp, root)?;
    let m = term_type(env, &mut tvs, &r.model, root)?;
    // ABS and INV are resolved and shape-checked up front, so a bad one is reported even when
    // no position needs it.
    if let Some(abs) = &r.via
        && unary(env, &mut tvs.clone(), abs, root)?.is_none()
    {
        return Err(vec![shape_error(r, "via", abs, "(-> Rep Abs)", &path)]);
    }
    if let Some(inv) = &r.when {
        let mut t = tvs.clone();
        let ok = match unary(env, &mut t, inv, root)? {
            Some((_, res)) => try_unify(env, &mut t, &[(&res, &Ty::bool())]),
            None => false,
        };
        if !ok {
            return Err(vec![shape_error(r, "when", inv, "(-> Rep Bool)", &path)]);
        }
    }
    let (fa, fr) = peel(&tvs, &f);
    let (ma, mr) = peel(&tvs, &m);
    if fa.len() != ma.len() {
        return Err(vec![
            Diagnostic::new(
                "refines.arity",
                format!(
                    "`{}` takes {} arguments but `{}` takes {}",
                    r.imp,
                    fa.len(),
                    r.model,
                    ma.len()
                ),
            )
            .at_path(&path)
            .hint(
                "the implementation and the model must take the same arguments, in the same order",
            ),
        ]);
    }
    let n = fa.len();
    let mut positions: Vec<(Position, Ty, Ty)> = fa
        .into_iter()
        .zip(ma)
        .enumerate()
        .map(|(i, (a, b))| (Position::Arg(i), a, b))
        .collect();
    positions.push((Position::Result, fr, mr));
    let mut mapped = Vec::new();
    for (pos, a, b) in &positions {
        if try_unify(env, &mut tvs, &[(a, b)]) {
            continue;
        }
        let fits = match &r.via {
            Some(abs) => {
                let mut t = tvs.clone();
                match unary(env, &mut t, abs, root)? {
                    Some((rep, ab)) if try_unify(env, &mut t, &[(a, &rep), (b, &ab)]) => {
                        tvs = t;
                        true
                    }
                    _ => false,
                }
            }
            None => false,
        };
        if !fits {
            let (fs, ms) = tvs.show_pair(a, b);
            let how = match &r.via {
                Some(abs) => format!(", and `{abs}` does not map one to the other"),
                None => String::new(),
            };
            return Err(vec![
                Diagnostic::new(
                    "type.mismatch",
                    format!(
                        "{pos}: `{}` has {fs} but `{}` has {ms}{how}",
                        r.imp, r.model
                    ),
                )
                .at_path(&path)
                .expected(ms)
                .actual(fs)
                .hint("each position must have the same type in both, or be mapped by `via ABS` from F's type to M's"),
            ]);
        }
        mapped.push(*pos);
    }
    if let Some(abs) = &r.via
        && mapped.is_empty()
    {
        return Err(vec![
            Diagnostic::new(
                "refines.via_unused",
                format!(
                    "every position already has the same type in `{}` and `{}`, so `via {abs}` maps nothing",
                    r.imp, r.model
                ),
            )
            .at_path(&path)
            .hint("drop `via`; it is only for positions whose types differ"),
        ]);
    }
    let mapped_args: Vec<usize> = mapped
        .iter()
        .filter_map(|p| match p {
            Position::Arg(i) => Some(*i),
            Position::Result => None,
        })
        .collect();
    if let Some(inv) = &r.when {
        if mapped_args.is_empty() {
            return Err(vec![
                Diagnostic::new(
                    "refines.when_without_via",
                    format!("`via` maps no argument, so `when {inv}` has nothing to apply to"),
                )
                .at_path(&path)
                .hint("drop `when`, or map an argument with `via`"),
            ]);
        }
        for i in &mapped_args {
            let mut t = tvs.clone();
            let Some((rep, res)) = unary(env, &mut t, inv, root)? else {
                return Err(vec![shape_error(r, "when", inv, "(-> Rep Bool)", &path)]);
            };
            if !try_unify(env, &mut t, &[(&res, &Ty::bool())]) {
                return Err(vec![shape_error(r, "when", inv, "(-> Rep Bool)", &path)]);
            }
            let arg_ty = &positions[*i].1;
            if !try_unify(env, &mut t, &[(arg_ty, &rep)]) {
                let (fs, ws) = t.show_pair(arg_ty, &rep);
                return Err(vec![
                    Diagnostic::new(
                        "type.mismatch",
                        format!(
                            "{}: `when {inv}` takes {ws}, but `{}` has {fs} there",
                            Position::Arg(*i),
                            r.imp
                        ),
                    )
                    .at_path(&path)
                    .expected(ws)
                    .actual(fs),
                ]);
            }
        }
    }
    let property = build(r, n, &mapped, &mapped_args);
    let checked = check_expr_at(env, &property, root).map_err(|ds| {
        ds.into_iter()
            .map(|mut d| {
                d.path = Some(r.name.clone());
                d
            })
            .collect::<Vec<_>>()
    })?;
    Ok(Refined {
        checked,
        mapped,
        expr: property,
    })
}

/// The property expression (see the module comment).
fn build(r: &RefinesDecl, n: usize, mapped: &[Position], mapped_args: &[usize]) -> Expr {
    let used: Vec<&str> = [
        Some(&r.imp),
        Some(&r.model),
        r.via.as_ref(),
        r.when.as_ref(),
    ]
    .into_iter()
    .flatten()
    .map(String::as_str)
    .collect();
    let params: Vec<String> = (1..=n)
        .map(|i| {
            let mut p = format!("x{i}");
            let mut k = 2;
            while used.contains(&p.as_str()) {
                p = format!("x{i}-{k}");
                k += 1;
            }
            p
        })
        .collect();
    let var = |s: &str| Expr::Var(s.to_string());
    let app = |f: &str, args: Vec<Expr>| {
        if args.is_empty() {
            var(f)
        } else {
            Expr::App(Box::new(var(f)), args)
        }
    };
    let abs = |p: Position, e: Expr| match &r.via {
        Some(a) if mapped.contains(&p) => Expr::App(Box::new(var(a)), vec![e]),
        _ => e,
    };
    let lhs = abs(
        Position::Result,
        app(&r.imp, params.iter().map(|x| var(x)).collect()),
    );
    let rhs = app(
        &r.model,
        params
            .iter()
            .enumerate()
            .map(|(i, x)| abs(Position::Arg(i), var(x)))
            .collect(),
    );
    let mut body = Expr::App(Box::new(var("eq")), vec![lhs, rhs]);
    if let Some(inv) = &r.when {
        // One precondition, a conjunction: (if (INV x1) (if (INV x2) (INV x3) false) false).
        let pre = mapped_args
            .iter()
            .rev()
            .map(|i| Expr::App(Box::new(var(inv)), vec![var(&params[*i])]))
            .reduce(|acc, p| {
                Expr::If(
                    Box::new(p),
                    Box::new(acc),
                    Box::new(Expr::Lit(Lit::Bool(false))),
                )
            })
            .expect("`when` was checked to have a mapped argument");
        body = Expr::If(
            Box::new(pre),
            Box::new(body),
            Box::new(Expr::Lit(Lit::Bool(true))),
        );
    }
    Expr::Fn(params, Box::new(body))
}
