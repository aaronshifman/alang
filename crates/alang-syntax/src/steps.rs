//! Node paths over the surface AST (W1b): the segments `AstPath` spells (`fn-body`, `arm[2]`,
//! `rhs`, …), walked over an `Expr` to the expression they name. Only expressions are
//! reachable: patterns, types and binders are not.

use crate::ast::Expr;

/// How far a path got before a segment named no expression, and the steps valid there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BadStep {
    /// How many segments named nodes (an `arm[i]`, `clause[i]` or `return` counts).
    pub consumed: usize,
    /// The steps that would continue from there.
    pub valid: Vec<String>,
}

/// The expression-valued child steps of `e`, in source order. A match arm lists as `arm[i]`
/// (continued by `rhs`), a handler clause as `clause[i]` / `return` (continued by
/// `clause-body`).
pub fn expr_steps(e: &Expr) -> Vec<String> {
    let n = |s: &str, k: usize| (0..k).map(|i| format!("{s}[{i}]")).collect::<Vec<_>>();
    let one = |s: &str| vec![s.to_string()];
    match e {
        Expr::Lit(_) | Expr::Var(_) | Expr::Hole(_) => vec![],
        Expr::Ctor(_, args) => n("arg", args.len()),
        Expr::App(_, args) => [one("head"), n("arg", args.len())].concat(),
        Expr::Fn(..) => one("fn-body"),
        Expr::Let(bs, _) => [n("bind", bs.len()), one("let-body")].concat(),
        Expr::If(..) => ["cond", "then", "else"].map(String::from).to_vec(),
        Expr::Match(_, arms) => [one("scrutinee"), n("arm", arms.len())].concat(),
        Expr::The(..) => one("expr"),
        Expr::Quote(_) => one("quoted"),
        Expr::Splice(_) => one("spliced"),
        Expr::Handle(h) => {
            let mut v = one("handled");
            v.extend(n("clause", h.clauses.len()));
            if h.ret.is_some() {
                v.push("return".into());
            }
            v
        }
        Expr::LetRec(lr) => [n("bind", lr.binds.len()), one("let-body")].concat(),
    }
}

/// `seg` split into its name and index: `arg[2]` is `("arg", Some(2))`, `then` is
/// `("then", None)`. A malformed index keeps the whole segment as the name.
fn split(seg: &str) -> (&str, Option<usize>) {
    if let Some((base, rest)) = seg.split_once('[')
        && let Some(Ok(k)) = rest.strip_suffix(']').map(str::parse)
    {
        return (base, Some(k));
    }
    (seg, None)
}

/// One step's target: an expression, or a node that is not one (a match arm, a handler
/// clause) whose body the next segment must name.
enum Step<E> {
    Expr(E),
    Mid(E, &'static str),
}

/// Both walkers, over `&Expr` and `&mut Expr`.
macro_rules! walker {
    ($(#[$doc:meta])* $name:ident, [$($m:tt)?], $get:ident, $opt:ident) => {
        $(#[$doc])*
        pub fn $name<'a>(
            root: &'a $($m)? Expr,
            segs: &[&str],
        ) -> Result<&'a $($m)? Expr, BadStep> {
            let mut cur = root;
            let mut i = 0;
            while i < segs.len() {
                let valid = expr_steps(&*cur);
                let bad = |consumed, valid| BadStep { consumed, valid };
                let next = match (cur, split(segs[i])) {
                    (Expr::Ctor(_, a) | Expr::App(_, a), ("arg", Some(k))) => {
                        a.$get(k).map(Step::Expr)
                    }
                    (Expr::App(f, _), ("head", None)) => Some(Step::Expr(&$($m)? **f)),
                    (Expr::Fn(_, b), ("fn-body", None)) => Some(Step::Expr(&$($m)? **b)),
                    (Expr::Let(_, b), ("let-body", None)) => Some(Step::Expr(&$($m)? **b)),
                    (Expr::Let(bs, _), ("bind", Some(k))) => {
                        bs.$get(k).map(|(_, v)| Step::Expr(v))
                    }
                    (Expr::LetRec(lr), ("let-body", None)) => Some(Step::Expr(&$($m)? lr.body)),
                    (Expr::LetRec(lr), ("bind", Some(k))) => {
                        lr.binds.$get(k).map(|b| Step::Expr(&$($m)? b.value))
                    }
                    (Expr::If(c, _, _), ("cond", None)) => Some(Step::Expr(&$($m)? **c)),
                    (Expr::If(_, t, _), ("then", None)) => Some(Step::Expr(&$($m)? **t)),
                    (Expr::If(_, _, e), ("else", None)) => Some(Step::Expr(&$($m)? **e)),
                    (Expr::Match(s, _), ("scrutinee", None)) => Some(Step::Expr(&$($m)? **s)),
                    (Expr::Match(_, arms), ("arm", Some(k))) => {
                        arms.$get(k).map(|a| Step::Mid(&$($m)? a.rhs, "rhs"))
                    }
                    (Expr::The(_, e), ("expr", None)) => Some(Step::Expr(&$($m)? **e)),
                    (Expr::Quote(e), ("quoted", None)) => Some(Step::Expr(&$($m)? **e)),
                    (Expr::Splice(e), ("spliced", None)) => Some(Step::Expr(&$($m)? **e)),
                    (Expr::Handle(h), ("handled", None)) => Some(Step::Expr(&$($m)? h.body)),
                    (Expr::Handle(h), ("return", None)) => {
                        h.ret.$opt().map(|r| Step::Mid(&$($m)? r.body, "clause-body"))
                    }
                    (Expr::Handle(h), ("clause", Some(k))) => {
                        h.clauses.$get(k).map(|c| Step::Mid(&$($m)? c.body, "clause-body"))
                    }
                    _ => None,
                };
                cur = match next {
                    None => return Err(bad(i, valid)),
                    Some(Step::Expr(e)) => e,
                    Some(Step::Mid(body, want)) => {
                        // An arm or a clause: the next segment must be its body.
                        if segs.get(i + 1) != Some(&want) {
                            return Err(bad(i + 1, vec![want.to_string()]));
                        }
                        i += 1;
                        body
                    }
                };
                i += 1;
            }
            Ok(cur)
        }
    };
}

walker!(
    /// The expression at `segs` below `root` (no leading name), or how far the walk got.
    expr_at_path,
    [],
    get,
    as_ref
);

walker!(
    /// `expr_at_path` for replacing the expression found.
    expr_at_path_mut,
    [mut],
    get_mut,
    as_mut
);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_expr;

    fn segs(p: &str) -> Vec<&str> {
        p.split('/').collect()
    }

    #[test]
    fn walks_if_app_and_match_segments() {
        let mut e = parse_expr("(fn (x) (if (< x 2) x (+ x 1)))").unwrap();
        let leaf = expr_at_path_mut(&mut e, &segs("fn-body/else/arg[1]")).unwrap();
        assert_eq!(*leaf, crate::Expr::Lit(crate::Lit::Int(1)));
        let m = parse_expr("(match s ((A) 1) ((B n) n))").unwrap();
        assert_eq!(
            expr_at_path(&m, &segs("arm[1]/rhs")).unwrap(),
            &crate::Expr::Var("n".into())
        );
    }

    #[test]
    fn cond_and_do_paths_are_their_desugared_ones() {
        let e = parse_expr("(cond (a 1) (b 2) (else 3))").unwrap();
        assert_eq!(
            expr_at_path(&e, &segs("else/then")).unwrap(),
            &crate::Expr::Lit(crate::Lit::Int(2))
        );
        let e = parse_expr("(do (f) (g))").unwrap();
        assert_eq!(
            expr_at_path(&e, &segs("bind[0]/head")).unwrap(),
            &crate::Expr::Var("f".into())
        );
        assert_eq!(
            expr_at_path(&e, &segs("let-body/head")).unwrap(),
            &crate::Expr::Var("g".into())
        );
    }

    #[test]
    fn walks_handler_clauses_return_letrec_and_head() {
        let e = parse_expr("(handle (f 1) (op (x k) (k x)) (return (r) (g r)))").unwrap();
        assert_eq!(
            expr_at_path(&e, &segs("handled/head")).unwrap(),
            &crate::Expr::Var("f".into())
        );
        assert_eq!(
            expr_at_path(&e, &segs("clause[0]/clause-body/arg[0]")).unwrap(),
            &crate::Expr::Var("x".into())
        );
        assert_eq!(
            expr_at_path(&e, &segs("return/clause-body/head")).unwrap(),
            &crate::Expr::Var("g".into())
        );
        assert_eq!(
            expr_at_path(&e, &segs("return/param[0]")).unwrap_err(),
            BadStep {
                consumed: 1,
                valid: vec!["clause-body".into()]
            }
        );
        let mut e = parse_expr("(letrec ((ev (fn (n) (od n))) (od (fn (n) n))) (ev 2))").unwrap();
        assert_eq!(
            expr_at_path(&e, &segs("bind[1]/fn-body")).unwrap(),
            &crate::Expr::Var("n".into())
        );
        *expr_at_path_mut(&mut e, &segs("let-body/arg[0]")).unwrap() =
            crate::Expr::Lit(crate::Lit::Int(3));
        assert_eq!(
            expr_at_path(&e, &segs("let-body/arg[0]")).unwrap(),
            &crate::Expr::Lit(crate::Lit::Int(3))
        );
    }

    #[test]
    fn a_bad_step_reports_how_far_it_got_and_the_steps_there() {
        let e = parse_expr("(fn (x) (if (< x 2) x (+ x 1)))").unwrap();
        let b = expr_at_path(&e, &segs("fn-body/elze/arg[0]")).unwrap_err();
        assert_eq!(b.consumed, 1);
        assert_eq!(b.valid, ["cond", "then", "else"]);
        let m = parse_expr("(match s ((A) 1))").unwrap();
        // An arm is not an expression; its pattern is not one either.
        assert_eq!(
            expr_at_path(&m, &segs("arm[0]")).unwrap_err().valid,
            ["rhs"]
        );
        assert_eq!(
            expr_at_path(&m, &segs("arm[0]/pat")).unwrap_err().valid,
            ["rhs"]
        );
        assert_eq!(
            expr_at_path(&m, &segs("arm[3]")).unwrap_err().valid,
            ["scrutinee", "arm[0]"]
        );
    }

    #[test]
    fn steps_list_every_expression_child() {
        let e = parse_expr("(let ((a 1) (b 2)) (f a b))").unwrap();
        assert_eq!(expr_steps(&e), ["bind[0]", "bind[1]", "let-body"]);
        let e = parse_expr("(the Int 1)").unwrap();
        assert_eq!(expr_steps(&e), ["expr"]);
        let e = parse_expr("(handle (f) (op (x k) (k x)) (return (r) r))").unwrap();
        assert_eq!(expr_steps(&e), ["handled", "clause[0]", "return"]);
        assert!(expr_steps(&parse_expr("x").unwrap()).is_empty());
    }
}
