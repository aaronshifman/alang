//! Mutants of a definition, made on its surface AST: one change at one place each. Mutants are
//! not checked here; adequacy runs each through `update`, which drops those that do not fit.
//! Order is deterministic: preorder over the body, then operator, then replacement. A mutant
//! whose definition equals an earlier one is dropped, so each change appears once.
//!
//! Code inside `(quote …)` is data, not behaviour, and is never mutated, including any
//! `(splice …)` within it.
//!
//! Operators that would only produce equivalent mutants are left out, because an equivalent
//! mutant always survives and so wrongly counts against the spec:
//! - `app.swap` skips the commutative builtins `+`, `*`, `+.`, `*.` and `eq`;
//! - `if.swap` skips an `if` whose branches are equal;
//! - there is no `not.insert`: `(if (not c) t f)` behaves as `(if c f t)`, which `if.swap`
//!   already gives, and for the same reason `not.drop` skips a `not` that is directly an `if`
//!   condition.

use std::collections::HashSet;

use alang_syntax::{AstPath, DefDecl, Expr, INT_MAX, INT_MIN, Lit, Pattern};
use alang_types::{Env, TypeInfo};

/// The version of the operator set below. Cached adequacy results are keyed by it, so bump it
/// whenever an operator is added, removed or changes which mutants it makes (or their order).
pub const OPERATORS_VERSION: u32 = 3;

#[derive(Debug, Clone, PartialEq)]
pub struct Mutant {
    pub operator: &'static str,
    /// Where the change is, e.g. `sort/body/fn-body/arm[1]/rhs`.
    pub path: String,
    /// The printed subexpression before and after.
    pub from: String,
    pub to: String,
    /// The whole mutated definition.
    pub def: DefDecl,
}

const CMP: &[(&str, &str)] = &[
    ("<", "<="),
    ("<=", "<"),
    (">", ">="),
    (">=", ">"),
    ("<.", "<=."),
    ("<=.", "<."),
    (">.", ">=."),
    (">=.", ">."),
];
const ARITH: &[(&str, &str)] = &[("+", "-"), ("-", "+"), ("+.", "-."), ("-.", "+.")];
/// Builtins whose arguments commute: swapping them gives an equivalent mutant.
const COMMUTATIVE: &[&str] = &["+", "*", "+.", "*.", "eq"];

fn print(e: &Expr) -> String {
    e.to_sexpr().to_string()
}

fn swapped(table: &[(&str, &str)], op: &str) -> Option<String> {
    table
        .iter()
        .find(|(a, _)| *a == op)
        .map(|(_, b)| b.to_string())
}

/// The variables a pattern binds, in order.
fn pattern_vars(p: &Pattern, out: &mut Vec<String>) {
    match p {
        Pattern::Var(n) => out.push(n.clone()),
        Pattern::Ctor(_, ps) => ps.iter().for_each(|q| pattern_vars(q, out)),
        Pattern::Wild | Pattern::Lit(_) => {}
    }
}

/// The children of `e` in preorder, with their paths and the locals in scope at each.
fn children<'a>(
    e: &'a Expr,
    path: &AstPath,
    scope: &[String],
) -> Vec<(&'a Expr, AstPath, Vec<String>)> {
    let same = || scope.to_vec();
    match e {
        Expr::Lit(_) | Expr::Var(_) | Expr::Hole(_) | Expr::Quote(_) | Expr::Splice(_) => {
            vec![]
        }
        Expr::Ctor(_, args) => args
            .iter()
            .enumerate()
            .map(|(i, a)| (a, path.arg(i), same()))
            .collect(),
        Expr::App(h, args) => {
            let mut out = vec![(&**h, path.head(), same())];
            out.extend(
                args.iter()
                    .enumerate()
                    .map(|(i, a)| (a, path.arg(i), same())),
            );
            out
        }
        Expr::Fn(params, b) => {
            let mut s = same();
            s.extend(params.iter().filter(|p| p.as_str() != "_").cloned());
            vec![(&**b, path.fn_body(), s)]
        }
        Expr::Let(binds, b) => {
            let mut s = same();
            let mut out = Vec::new();
            for (i, (n, v)) in binds.iter().enumerate() {
                out.push((v, path.bind(i), s.clone()));
                if n != "_" {
                    s.push(n.clone());
                }
            }
            out.push((&**b, path.let_body(), s));
            out
        }
        Expr::If(c, t, f) => vec![
            (&**c, path.cond(), same()),
            (&**t, path.then_branch(), same()),
            (&**f, path.else_branch(), same()),
        ],
        Expr::Match(s, arms) => {
            let mut out = vec![(&**s, path.scrutinee(), same())];
            for (i, a) in arms.iter().enumerate() {
                let mut sc = same();
                pattern_vars(&a.pat, &mut sc);
                out.push((&a.rhs, path.arm(i).rhs(), sc));
            }
            out
        }
        Expr::The(_, x) => vec![(&**x, path.expr(), same())],
        // The handled body, then each clause body (its binders in scope), then the return body.
        Expr::Handle(h) => {
            let mut out = vec![(&h.body, path.handled(), same())];
            for (i, c) in h.clauses.iter().enumerate() {
                let mut sc = same();
                sc.extend(
                    c.params
                        .iter()
                        .chain(std::iter::once(&c.resume))
                        .filter(|p| p.as_str() != "_")
                        .cloned(),
                );
                out.push((&c.body, path.clause(i).clause_body(), sc));
            }
            if let Some(r) = &h.ret {
                let mut sc = same();
                if r.param != "_" {
                    sc.push(r.param.clone());
                }
                out.push((&r.body, path.ret().clause_body(), sc));
            }
            out
        }
        // Each value, then the body; every member is in scope in all of them.
        Expr::LetRec(lr) => {
            let mut s = same();
            s.extend(lr.binds.iter().map(|b| b.name.clone()));
            let mut out: Vec<_> = lr
                .binds
                .iter()
                .enumerate()
                .map(|(i, b)| (&b.value, path.bind(i), s.clone()))
                .collect();
            out.push((&lr.body, path.let_body(), s));
            out
        }
    }
}

/// The `i`-th child of `e`, in the order `children` gives.
fn child_mut(e: &mut Expr, i: usize) -> &mut Expr {
    match e {
        Expr::Ctor(_, args) => &mut args[i],
        Expr::App(h, args) => {
            if i == 0 {
                h
            } else {
                &mut args[i - 1]
            }
        }
        Expr::Fn(_, b) => b,
        Expr::Let(binds, b) => {
            if i < binds.len() {
                &mut binds[i].1
            } else {
                b
            }
        }
        Expr::If(c, t, f) => match i {
            0 => c,
            1 => t,
            _ => f,
        },
        Expr::Match(s, arms) => {
            if i == 0 {
                s
            } else {
                &mut arms[i - 1].rhs
            }
        }
        Expr::The(_, x) => x,
        Expr::Handle(h) => {
            if i == 0 {
                &mut h.body
            } else if i <= h.clauses.len() {
                &mut h.clauses[i - 1].body
            } else {
                &mut h
                    .ret
                    .as_mut()
                    .expect("`children` gives a return body last")
                    .body
            }
        }
        Expr::LetRec(lr) => {
            if i < lr.binds.len() {
                &mut lr.binds[i].value
            } else {
                &mut lr.body
            }
        }
        Expr::Lit(_) | Expr::Var(_) | Expr::Hole(_) | Expr::Quote(_) | Expr::Splice(_) => {
            unreachable!("`children` gives these no children")
        }
    }
}

fn replaced(body: &Expr, route: &[usize], with: Expr) -> Expr {
    let mut out = body.clone();
    let mut at = &mut out;
    for &i in route {
        at = child_mut(at, i);
    }
    *at = with;
    out
}

/// The replacements for node `e`, in operator-table order. `is_cond` is whether `e` is directly
/// the condition of an `if`.
fn at_node(env: &Env, e: &Expr, scope: &[String], is_cond: bool) -> Vec<(&'static str, Expr)> {
    let mut out: Vec<(&'static str, Expr)> = Vec::new();
    // lit.int, lit.bool, lit.string, lit.bytes
    if let Expr::Lit(Lit::Int(n)) = e {
        let mut seen = vec![*n];
        let cands = [
            Some(0),
            n.checked_add(1).filter(|v| *v <= INT_MAX),
            n.checked_sub(1).filter(|v| *v >= INT_MIN),
            Some(INT_MAX),
            Some(INT_MIN),
        ];
        for v in cands.into_iter().flatten() {
            if !seen.contains(&v) {
                seen.push(v);
                out.push(("lit.int", Expr::Lit(Lit::Int(v))));
            }
        }
    }
    if let Expr::Lit(Lit::Bool(b)) = e {
        out.push(("lit.bool", Expr::Lit(Lit::Bool(!b))));
    }
    if let Expr::Lit(Lit::Str(s)) = e
        && !s.is_empty()
    {
        out.push(("lit.string", Expr::Lit(Lit::Str(String::new()))));
    }
    // A Bytes literal becomes `#x""` and the literal with its first byte XOR-ed with 1; neither
    // coincides with a non-empty original, and the empty literal has no mutants.
    if let Expr::Lit(Lit::Bytes(b)) = e
        && let Some((first, rest)) = b.split_first()
    {
        out.push(("lit.bytes", Expr::Lit(Lit::Bytes(Vec::new()))));
        let mut flipped = vec![first ^ 1];
        flipped.extend_from_slice(rest);
        out.push(("lit.bytes", Expr::Lit(Lit::Bytes(flipped))));
    }
    // if.swap, if.const
    if let Expr::If(c, t, f) = e {
        if t != f {
            out.push(("if.swap", Expr::If(c.clone(), f.clone(), t.clone())));
        }
        for b in [true, false] {
            if **c != Expr::Lit(Lit::Bool(b)) {
                out.push((
                    "if.const",
                    Expr::If(Box::new(Expr::Lit(Lit::Bool(b))), t.clone(), f.clone()),
                ));
            }
        }
    }
    // cmp.swap, arith.swap
    if let Expr::App(h, args) = e
        && let Expr::Var(op) = &**h
        && !scope.contains(op)
    {
        if let Some(o) = swapped(CMP, op) {
            out.push(("cmp.swap", Expr::App(Box::new(Expr::Var(o)), args.clone())));
        }
        if let Some(o) = swapped(ARITH, op) {
            out.push((
                "arith.swap",
                Expr::App(Box::new(Expr::Var(o)), args.clone()),
            ));
        }
    }
    // not.drop: only the builtin `not`, and not directly an `if` condition (`if.swap` has it).
    if let Expr::App(h, a) = e
        && a.len() == 1
        && **h == Expr::Var("not".into())
        && !scope.iter().any(|n| n == "not")
        && !is_cond
    {
        out.push(("not.drop", a[0].clone()));
    }
    // arm.body
    if let Expr::Match(s, arms) = e
        && arms.len() > 1
    {
        for i in 0..arms.len() {
            for j in 0..arms.len() {
                if i != j && arms[i].rhs != arms[j].rhs {
                    let mut a = arms.clone();
                    a[i].rhs = arms[j].rhs.clone();
                    out.push(("arm.body", Expr::Match(s.clone(), a)));
                }
            }
        }
    }
    // app.swap, except on a commutative builtin
    let commutative = |h: &Expr| matches!(h, Expr::Var(op) if COMMUTATIVE.contains(&op.as_str()) && !scope.contains(op));
    if let Expr::App(h, args) = e
        && !commutative(h)
    {
        for i in 0..args.len() {
            for j in i + 1..args.len() {
                if args[i] != args[j] {
                    let mut a = args.clone();
                    a.swap(i, j);
                    out.push(("app.swap", Expr::App(h.clone(), a)));
                }
            }
        }
    }
    // ctor.nullary
    if let Expr::Ctor(name, args) = e
        && !args.is_empty()
        && let Some((ty, _)) = env.ctors.get(name)
        && let Some(TypeInfo::Data(d)) = env.types.get(ty)
    {
        for c in d.ctors.iter().filter(|c| c.fields.is_empty()) {
            out.push(("ctor.nullary", Expr::Ctor(c.name.clone(), vec![])));
        }
    }
    // var.replace
    if let Expr::Var(x) = e
        && scope.contains(x)
    {
        let mut seen: Vec<&String> = Vec::new();
        for y in scope {
            if y != x && !seen.contains(&y) {
                seen.push(y);
                out.push(("var.replace", Expr::Var(y.clone())));
            }
        }
    }
    out
}

fn visit(
    env: &Env,
    e: &Expr,
    path: &AstPath,
    scope: &[String],
    is_cond: bool,
    route: &mut Vec<usize>,
    out: &mut Vec<(Vec<usize>, AstPath, &'static str, Expr, Expr)>,
) {
    for (op, with) in at_node(env, e, scope, is_cond) {
        out.push((route.clone(), path.clone(), op, e.clone(), with));
    }
    for (i, (c, cpath, cscope)) in children(e, path, scope).into_iter().enumerate() {
        route.push(i);
        let cond = matches!(e, Expr::If(..)) && i == 0;
        visit(env, c, &cpath, &cscope, cond, route, out);
        route.pop();
    }
}

/// Every single-change mutant of `def`'s body, in deterministic order. `def` is a stored form
/// (full names, as `Codebase::stored_source` gives it), so `ctor.nullary` finds a namespaced
/// constructor in `env` and its mutants name constructors in full too.
pub fn mutants(env: &Env, def: &DefDecl) -> Vec<Mutant> {
    let mut sites = Vec::new();
    visit(
        env,
        &def.body,
        &AstPath::root(def.name.clone()).body(),
        &[],
        false,
        &mut Vec::new(),
        &mut sites,
    );
    let mut out: Vec<Mutant> = Vec::new();
    // Two changes at different places can give the same definition; keep the first. Bodies are
    // keyed by their printed form, which parses back to the same AST, so this is exact.
    let mut seen: HashSet<String> = HashSet::from([print(&def.body)]);
    for (route, path, operator, from, to) in sites {
        let body = replaced(&def.body, &route, to.clone());
        if !seen.insert(print(&body)) {
            continue;
        }
        out.push(Mutant {
            operator,
            path: path.to_string(),
            from: print(&from),
            to: print(&to),
            def: DefDecl {
                name: def.name.clone(),
                ann: def.ann.clone(),
                body,
            },
        });
    }
    out
}
