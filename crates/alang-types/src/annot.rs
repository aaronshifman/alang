//! Surface types (annotations, constructor fields) → internal types.

use std::collections::HashMap;

use alang_syntax::{AstPath, Diagnostic, EffLabel, EffRow, Repair, Type as SType};

use crate::effects::Labels;
use crate::env::{Env, TypeInfo};
use crate::suggest::suggest;
use crate::ty::{Scheme, SchemeVar, Ty, ULabel, map_labels, normalize_labels};

/// Where a variable name is used in a type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VarKind {
    Type,
    /// The tail of an effect row: `e` in `(! [io | e] T)` or `(! e T)`.
    Row,
}

/// What an arrow written without `!` gets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Holes {
    /// A quantified row variable (builtins, and annotations whose holes the caller instantiates).
    Quantify,
    /// This closed row (data constructor fields).
    Closed(Labels),
}

/// A converted annotation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Annotation {
    pub scheme: Scheme,
    /// One per `RowGen` of `scheme`, in index order: the declared name of an explicit row
    /// variable, or `None` for a hole.
    pub rows: Vec<Option<String>>,
}

/// Every variable name `t` uses, with how it is used, in order of first occurrence. A name used
/// both ways appears once per kind. A variable given to a data type at one of its row parameters
/// (`e` in `(Handler e)`, H10) is used as a row.
pub fn var_kinds(env: &Env, t: &SType) -> Vec<(String, VarKind)> {
    fn push(n: &str, k: VarKind, out: &mut Vec<(String, VarKind)>) {
        if !out.iter().any(|(m, j)| m == n && *j == k) {
            out.push((n.to_string(), k));
        }
    }
    fn go(env: &Env, t: &SType, out: &mut Vec<(String, VarKind)>) {
        match t {
            SType::Var(n) => push(n, VarKind::Type, out),
            SType::Con(n, args) => {
                for (i, a) in args.iter().enumerate() {
                    match a {
                        SType::Var(v) if row_param(env, n, i) => push(v, VarKind::Row, out),
                        _ => go(env, a, out),
                    }
                }
            }
            SType::Fun(args, r) => {
                args.iter().for_each(|a| go(env, a, out));
                go(env, r, out);
            }
            SType::Forall(_, b) => go(env, b, out),
            SType::Eff(r, b) => {
                row(env, r, out);
                go(env, b, out);
            }
            SType::Row(r) => row(env, r, out),
        }
    }
    fn row(env: &Env, r: &EffRow, out: &mut Vec<(String, VarKind)>) {
        for l in &r.labels {
            if let EffLabel::User(_, args) = l {
                args.iter().for_each(|a| go(env, a, out));
            }
        }
        if let Some(v) = &r.tail {
            push(v, VarKind::Row, out);
        }
    }
    let mut out = Vec::new();
    go(env, t, &mut out);
    out
}

/// Whether parameter `i` of the type named `n` is a row (H10).
fn row_param(env: &Env, n: &str, i: usize) -> bool {
    env.data(n)
        .and_then(|d| d.row_params.get(i).copied())
        .unwrap_or(false)
}

/// Converts a `forall`-free surface type. `lookup_var` resolves variable names by kind; `hole`
/// gives the row of an arrow written without `!`.
pub fn convert_type(
    env: &Env,
    t: &SType,
    lookup_var: &dyn Fn(&str, VarKind) -> Option<Ty>,
    hole: &mut dyn FnMut() -> Ty,
    path: &AstPath,
) -> Result<Ty, Diagnostic> {
    match t {
        SType::Var(n) => lookup_var(n, VarKind::Type).ok_or_else(|| {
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
                if env.effect_decls.contains_key(n) {
                    return Err(
                        d.hint(format!("`{n}` is an effect; name it in a row: (! [{n}] T)"))
                    );
                }
                return Err(match suggest(n, env.types.keys().map(String::as_str)) {
                    Some(s) => d
                        .hint(format!("did you mean `{s}`?"))
                        .repair(Repair::Rename {
                            from: n.clone(),
                            to: s.to_string(),
                        }),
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
                .map(|(i, a)| {
                    let apath = path.arg(i);
                    if !row_param(env, n, i) {
                        return convert_type(env, a, lookup_var, hole, &apath);
                    }
                    // A row argument is always a `Row` node, `[| e]` for a bare variable.
                    let tail_only = |v: &String| EffRow {
                        labels: vec![],
                        tail: Some(v.clone()),
                    };
                    match a {
                        SType::Var(v) => convert_row(env, &tail_only(v), lookup_var, hole, &apath),
                        SType::Row(r) => convert_row(env, r, lookup_var, hole, &apath),
                        _ => Err(Diagnostic::new(
                            "type.kind_mismatch",
                            format!(
                                "`{n}` takes an effect row as argument {}, but this is a type",
                                i + 1
                            ),
                        )
                        .at_path(&apath)
                        .hint("write a row, such as [], [io] or [io (State Int) | e]")),
                    }
                })
                .collect::<Result<Vec<_>, _>>()?;
            // An alias (another name of a structurally identical data type) is that type.
            let name = match info {
                TypeInfo::Data(d) => d.name.clone(),
                TypeInfo::Builtin { .. } => n.clone(),
            };
            Ok(Ty::Con(name, args))
        }
        SType::Fun(args, res) => {
            let args: Vec<Ty> = if args.is_empty() {
                vec![Ty::unit()]
            } else {
                args.iter()
                    .enumerate()
                    .map(|(i, a)| convert_type(env, a, lookup_var, hole, &path.arg(i)))
                    .collect::<Result<_, _>>()?
            };
            let rpath = path.result();
            let (last_row, res) = match &**res {
                SType::Eff(r, inner) => (
                    convert_row(env, r, lookup_var, hole, &rpath.child("row"))?,
                    convert_type(env, inner, lookup_var, hole, &rpath.result())?,
                ),
                other => (
                    Ty::open_row(Labels::EMPTY, hole()),
                    convert_type(env, other, lookup_var, hole, &rpath)?,
                ),
            };
            // Outer arrows are partial applications: holes. The written row is the innermost's.
            let mut rows: Vec<Ty> = (1..args.len())
                .map(|_| Ty::open_row(Labels::EMPTY, hole()))
                .collect();
            rows.push(last_row);
            Ok(args
                .into_iter()
                .zip(rows)
                .rev()
                .fold(res, |acc, (a, e)| Ty::arrow(a, e, acc)))
        }
        SType::Forall(..) => Err(Diagnostic::new(
            "type.higher_rank",
            "`forall` is only allowed at the top of a definition's type",
        )
        .at_path(path)
        .hint("move the quantifier outward: (forall (a ...) TYPE)")),
        SType::Eff(..) => Err(Diagnostic::new(
            "type.misplaced_effect",
            "an effect row (! ROW T) can only be the result of ->",
        )
        .at_path(path)
        .hint("write it as (-> A (! [io] B))")),
        // A row where a type belongs: the argument of a type that takes a type there (row
        // arguments are converted by the `Con` case above).
        SType::Row(_) => Err(Diagnostic::new(
            "type.kind_mismatch",
            "an effect row is written where a type is expected",
        )
        .at_path(path)
        .hint(
            "only a data type's row parameter takes a row, as `e` in \
             (data (Handler e) (H (-> Int (! e Int))))",
        )),
    }
}

fn convert_row(
    env: &Env,
    r: &EffRow,
    lookup_var: &dyn Fn(&str, VarKind) -> Option<Ty>,
    hole: &mut dyn FnMut() -> Ty,
    path: &AstPath,
) -> Result<Ty, Diagnostic> {
    let mut labels = Labels::EMPTY;
    let mut user: Vec<ULabel> = Vec::new();
    for (i, l) in r.labels.iter().enumerate() {
        match l {
            EffLabel::Builtin(l) => {
                let Some(one) = Labels::from_name(l) else {
                    return Err(Diagnostic::new(
                        "type.unknown_effect",
                        format!("unknown effect `{l}`"),
                    )
                    .at_path(path)
                    .hint("the effects are io, st, exn, div and async"));
                };
                labels = labels.union(one);
            }
            EffLabel::User(n, args) => {
                let Some(info) = env.effect(n) else {
                    let d = Diagnostic::new("type.unknown_effect", format!("unknown effect `{n}`"))
                        .at_path(path);
                    if env.types.contains_key(n) {
                        return Err(d.hint(format!(
                            "`{n}` is a type, not an effect; a row names effects, declared \
                             with (effect NAME (OP : (-> ARG ... RESULT)) ...)"
                        )));
                    }
                    return Err(
                        match suggest(n, env.effect_decls.keys().map(String::as_str)) {
                            Some(s) => {
                                d.hint(format!("did you mean `{s}`?"))
                                    .repair(Repair::Rename {
                                        from: n.clone(),
                                        to: s.to_string(),
                                    })
                            }
                            None => d.hint(
                                "the built-in effects are io, st, exn, div and async; declare \
                                 others with (effect NAME (OP : (-> ARG ... RESULT)) ...)",
                            ),
                        },
                    );
                };
                if info.params.len() != args.len() {
                    let shape = if info.params.is_empty() {
                        n.clone()
                    } else {
                        format!("({n} {})", info.params.join(" "))
                    };
                    return Err(Diagnostic::new(
                        "type.kind_mismatch",
                        format!(
                            "effect `{n}` takes {} type argument(s), got {}",
                            info.params.len(),
                            args.len()
                        ),
                    )
                    .at_path(path)
                    .expected(info.params.len().to_string())
                    .actual(args.len().to_string())
                    .hint(format!("write the label as {shape}")));
                }
                let lpath = path.indexed("label", i);
                let args = args
                    .iter()
                    .enumerate()
                    .map(|(j, a)| convert_type(env, a, lookup_var, hole, &lpath.arg(j)))
                    .collect::<Result<Vec<_>, _>>()?;
                // The label is the effect's own name: in the store, two names can be one effect
                // (H25), and the checker must see one. Two of them in one row are one label.
                match user.iter().find(|u| u.name == info.name) {
                    Some(u) if u.args == args => {}
                    Some(_) => {
                        return Err(Diagnostic::new(
                            "type.effect_mismatch",
                            format!(
                                "`{n}` is the effect `{}`, which this row already names with \
                                 other arguments",
                                info.name
                            ),
                        )
                        .at_path(path)
                        .hint(
                            "a row names each effect once, and its names are one effect: give \
                             them the same arguments, or drop one",
                        ));
                    }
                    None => user.push(ULabel {
                        name: info.name.clone(),
                        args,
                    }),
                }
            }
        }
    }
    // Labels in one written row are unique by name (the parser checks), and aliases of one
    // effect were merged above.
    match &r.tail {
        None => Ok(Ty::Row(labels, normalize_labels(user), None)),
        Some(v) => match lookup_var(v, VarKind::Row) {
            Some(t) => Ok(Ty::open_row_with(labels, user, t)),
            None => Err(Diagnostic::new(
                "type.unbound_type_var",
                format!("row variable `{v}` is not in scope"),
            )
            .at_path(path)
            .hint(format!(
                "declare it with (forall ({v}) ...) at the top of the definition's type"
            ))),
        },
    }
}

/// While converting an annotation, explicit row variable `i` is `RowGen(ROW_BASE + i)` and the
/// n-th hole is `RowGen(HOLE_BASE + n)`, until renumbering.
const ROW_BASE: u32 = 1 << 20;
const HOLE_BASE: u32 = 1 << 21;

/// A `def` annotation (or a builtin's type): leading (possibly nested) `forall`s, flattened, then
/// a `forall`-free type. Each declared name is a type variable or a row variable, by use. First-
/// order flags start false; inference sets them.
pub fn annotation_scheme(env: &Env, t: &SType, path: &AstPath) -> Result<Scheme, Diagnostic> {
    annotation(env, t, path, Holes::Quantify).map(|a| a.scheme)
}

/// A `def` or spec annotation (or a builtin's type): leading `forall`s, flattened, then a
/// `forall`-free type. Each declared name is a type variable or a row variable, by use.
pub fn annotation(
    env: &Env,
    t: &SType,
    path: &AstPath,
    holes: Holes,
) -> Result<Annotation, Diagnostic> {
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
    let kinds = var_kinds(env, body);
    for (i, n) in names.iter().enumerate() {
        let used = |k: VarKind| kinds.iter().any(|(m, j)| m == n && *j == k);
        if used(VarKind::Type) && used(VarKind::Row) {
            let (p, j) = &decls[i];
            return Err(Diagnostic::new(
                "type.kind_mismatch",
                format!("`{n}` is used both as a type and as an effect row"),
            )
            .at_path(&p.var(*j)));
        }
    }
    let lookup = |n: &str, k: VarKind| {
        names.iter().position(|m| m == n).map(|i| match k {
            VarKind::Type => Ty::Gen(i as u32),
            VarKind::Row => Ty::RowGen(ROW_BASE + i as u32),
        })
    };
    let mut n_holes = 0;
    let mut hole = || match holes {
        Holes::Quantify => {
            n_holes += 1;
            Ty::RowGen(HOLE_BASE + n_holes - 1)
        }
        Holes::Closed(l) => Ty::closed_row(l),
    };
    let ty = convert_type(env, body, &lookup, &mut hole, &body_path)?;
    // Normalize: the scheme's variables are exactly those used, in first-occurrence order, so
    // quantifier order and spelling never affect a definition's identity. Rows likewise.
    let mut order: Vec<u32> = Vec::new();
    let mut row_order: Vec<u32> = Vec::new();
    first_occurrences(&ty, &mut order, &mut row_order);
    let declared_used =
        |i: usize| order.contains(&(i as u32)) || row_order.contains(&(ROW_BASE + i as u32));
    if let Some(unused) = (0..names.len()).find(|i| !declared_used(*i)) {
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
    let gens: HashMap<u32, u32> = order
        .iter()
        .enumerate()
        .map(|(new, old)| (*old, new as u32))
        .collect();
    let row_gens: HashMap<u32, u32> = row_order
        .iter()
        .enumerate()
        .map(|(new, old)| (*old, new as u32))
        .collect();
    Ok(Annotation {
        scheme: Scheme {
            vars: order
                .iter()
                .map(|old| SchemeVar {
                    name: names[*old as usize].clone(),
                    first_order: false,
                    sendable: false,
                })
                .collect(),
            rows: row_order.len() as u32,
            task_rows: vec![],
            ty: renumber(&ty, &gens, &row_gens),
        },
        rows: row_order
            .iter()
            .map(|old| (*old < HOLE_BASE).then(|| names[(*old - ROW_BASE) as usize].clone()))
            .collect(),
    })
}

/// `Gen` and `RowGen` indices in order of first occurrence (the traversal of `Tvs::free_vars`
/// and `Tvs::free_row_vars`).
fn first_occurrences(t: &Ty, gens: &mut Vec<u32>, rows: &mut Vec<u32>) {
    match t {
        Ty::Gen(i) => {
            if !gens.contains(i) {
                gens.push(*i);
            }
        }
        Ty::RowGen(i) => {
            if !rows.contains(i) {
                rows.push(*i);
            }
        }
        Ty::Con(_, args) => args.iter().for_each(|a| first_occurrences(a, gens, rows)),
        Ty::Fun(a, e, r) => {
            first_occurrences(a, gens, rows);
            first_occurrences(e, gens, rows);
            first_occurrences(r, gens, rows);
        }
        Ty::Row(_, u, tail) => {
            for x in u.iter().flat_map(|u| &u.args) {
                first_occurrences(x, gens, rows);
            }
            if let Some(tail) = tail {
                first_occurrences(tail, gens, rows);
            }
        }
        Ty::Var(_) | Ty::Skolem(..) => {}
    }
}

fn renumber(t: &Ty, gens: &HashMap<u32, u32>, rows: &HashMap<u32, u32>) -> Ty {
    match t {
        Ty::Gen(i) => Ty::Gen(gens[i]),
        Ty::RowGen(i) => Ty::RowGen(rows[i]),
        Ty::Con(n, args) => Ty::Con(
            n.clone(),
            args.iter().map(|a| renumber(a, gens, rows)).collect(),
        ),
        Ty::Fun(a, e, r) => Ty::arrow(
            renumber(a, gens, rows),
            renumber(e, gens, rows),
            renumber(r, gens, rows),
        ),
        Ty::Row(l, u, None) => Ty::Row(*l, map_labels(u, |x| renumber(x, gens, rows)), None),
        Ty::Row(l, u, Some(tail)) => Ty::open_row_with(
            *l,
            map_labels(u, |x| renumber(x, gens, rows)),
            renumber(tail, gens, rows),
        ),
        Ty::Var(_) | Ty::Skolem(..) => t.clone(),
    }
}
