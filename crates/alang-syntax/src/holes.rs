//! Typed holes in surface expressions (TH1): numbering, and finding them.

use crate::ast::{Expr, Hole};

/// A hole's label as reports, faults and `fill` show it: `?acc` for a named hole, `?3` for an
/// anonymous one (its number).
pub fn hole_label(name: Option<&str>, index: u32) -> String {
    match name {
        Some(n) => format!("?{n}"),
        None => format!("?{index}"),
    }
}

/// Whether a symbol is a hole token: it starts with `?`.
pub fn is_hole_token(s: &str) -> bool {
    s.starts_with('?')
}

/// Whether a name has a segment that starts with `?` (`?q`, `geo.?q`, `a.?b.c`). Such a name
/// can't be bound: printed short in a namespace, it would re-read as a hole.
pub fn has_hole_segment(s: &str) -> bool {
    crate::names::segments(s).iter().any(|g| is_hole_token(g))
}

/// Whether `name` (after the `?`) may name a hole: a plain variable name, lowercase first,
/// with no `.`.
pub(crate) fn hole_name_ok(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_lowercase())
        && !name.contains('.')
        && crate::convert::is_var_name(name)
}

/// The expression's children in pre-order, which is the order `to_sexpr` prints them.
/// Keep this order the same as `number_holes`'s.
fn children(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::Lit(_) | Expr::Var(_) | Expr::Hole(_) => vec![],
        Expr::Ctor(_, args) => args.iter().collect(),
        Expr::App(f, args) => std::iter::once(&**f).chain(args).collect(),
        Expr::Fn(_, b) | Expr::The(_, b) | Expr::Quote(b) | Expr::Splice(b) => vec![b],
        Expr::Let(binds, b) => binds.iter().map(|(_, v)| v).chain([&**b]).collect(),
        Expr::If(c, t, el) => vec![c, t, el],
        Expr::Match(s, arms) => std::iter::once(&**s)
            .chain(arms.iter().map(|a| &a.rhs))
            .collect(),
        Expr::Handle(h) => std::iter::once(&h.body)
            .chain(h.clauses.iter().map(|c| &c.body))
            .chain(h.ret.iter().map(|r| &r.body))
            .collect(),
        // Each binding's value in order, then the body (LR1).
        Expr::LetRec(lr) => lr
            .binds
            .iter()
            .map(|b| &b.value)
            .chain([&lr.body])
            .collect(),
    }
}

/// Every hole occurrence of `e`, in pre-order. Iterative: expressions can be deep.
pub fn holes_in(e: &Expr) -> Vec<&Hole> {
    let mut out = Vec::new();
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if let Expr::Hole(h) = e {
            out.push(h);
        }
        let mut cs = children(e);
        cs.reverse();
        stack.extend(cs);
    }
    out
}

/// Numbers `e`'s holes 1.. in pre-order. Iterative, like `holes_in`.
/// Keep its child order the same as `children`'s.
pub fn number_holes(e: &mut Expr) {
    let mut next = 1;
    let mut stack: Vec<&mut Expr> = vec![e];
    while let Some(e) = stack.pop() {
        let mut kids: Vec<&mut Expr> = match e {
            Expr::Hole(h) => {
                h.index = next;
                next += 1;
                vec![]
            }
            Expr::Lit(_) | Expr::Var(_) => vec![],
            Expr::Ctor(_, args) => args.iter_mut().collect(),
            Expr::App(f, args) => std::iter::once(&mut **f).chain(args.iter_mut()).collect(),
            Expr::Fn(_, b) | Expr::The(_, b) | Expr::Quote(b) | Expr::Splice(b) => vec![&mut **b],
            Expr::Let(binds, b) => binds.iter_mut().map(|(_, v)| v).chain([&mut **b]).collect(),
            Expr::If(c, t, el) => vec![&mut **c, &mut **t, &mut **el],
            Expr::Match(s, arms) => std::iter::once(&mut **s)
                .chain(arms.iter_mut().map(|a| &mut a.rhs))
                .collect(),
            Expr::Handle(h) => {
                let h = &mut **h;
                std::iter::once(&mut h.body)
                    .chain(h.clauses.iter_mut().map(|c| &mut c.body))
                    .chain(h.ret.iter_mut().map(|r| &mut r.body))
                    .collect()
            }
            Expr::LetRec(lr) => {
                let lr = &mut **lr;
                lr.binds
                    .iter_mut()
                    .map(|b| &mut b.value)
                    .chain([&mut lr.body])
                    .collect()
            }
        };
        kids.reverse();
        stack.extend(kids);
    }
}
