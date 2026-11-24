//! Mutants of a definition, made on its surface AST: one change at one place each. Mutants are
//! not checked here; adequacy runs each through `update`, which drops those that do not fit.
//! Order is deterministic: preorder over the body, then operator, then replacement.

use alang_syntax::{AstPath, DefDecl, Expr, INT_MAX, INT_MIN, Lit, Pattern};
use alang_types::{Env, TypeInfo};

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
        Expr::Lit(_) | Expr::Var(_) | Expr::Quote(_) | Expr::Splice(_) => vec![],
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
        Expr::Lit(_) | Expr::Var(_) | Expr::Quote(_) | Expr::Splice(_) => {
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

/// The replacements for node `e`, in operator-table order.
fn at_node(env: &Env, e: &Expr, scope: &[String]) -> Vec<(&'static str, Expr)> {
    let mut out: Vec<(&'static str, Expr)> = Vec::new();
    // lit.int, lit.bool, lit.string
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
    // if.swap, if.const
    if let Expr::If(c, t, f) = e {
        out.push(("if.swap", Expr::If(c.clone(), f.clone(), t.clone())));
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
    // not.drop, not.insert
    // Both refer to the builtin `not`, so neither applies where a local shadows it.
    let not_shadowed = scope.iter().any(|n| n == "not");
    let is_not =
        |x: &Expr| matches!(x, Expr::App(h, a) if a.len() == 1 && **h == Expr::Var("not".into()));
    if is_not(e)
        && !not_shadowed
        && let Expr::App(_, a) = e
    {
        out.push(("not.drop", a[0].clone()));
    }
    if let Expr::If(c, t, f) = e
        && !is_not(c)
        && !not_shadowed
    {
        let negated = Expr::App(Box::new(Expr::Var("not".into())), vec![(**c).clone()]);
        out.push((
            "not.insert",
            Expr::If(Box::new(negated), t.clone(), f.clone()),
        ));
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
    // app.swap
    if let Expr::App(h, args) = e {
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
    route: &mut Vec<usize>,
    out: &mut Vec<(Vec<usize>, AstPath, &'static str, Expr, Expr)>,
) {
    for (op, with) in at_node(env, e, scope) {
        out.push((route.clone(), path.clone(), op, e.clone(), with));
    }
    for (i, (c, cpath, cscope)) in children(e, path, scope).into_iter().enumerate() {
        route.push(i);
        visit(env, c, &cpath, &cscope, route, out);
        route.pop();
    }
}

/// Every single-change mutant of `def`'s body, in deterministic order.
pub fn mutants(env: &Env, def: &DefDecl) -> Vec<Mutant> {
    let mut sites = Vec::new();
    visit(
        env,
        &def.body,
        &AstPath::root(def.name.clone()).body(),
        &[],
        &mut Vec::new(),
        &mut sites,
    );
    sites
        .into_iter()
        .map(|(route, path, operator, from, to)| Mutant {
            operator,
            path: path.to_string(),
            from: print(&from),
            to: print(&to),
            def: DefDecl {
                name: def.name.clone(),
                ann: def.ann.clone(),
                body: replaced(&def.body, &route, to),
            },
        })
        .collect()
}
