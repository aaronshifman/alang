//! `scalars` (P1): which variables always hold an Int, Bool, Char or Unit word.
#![allow(clippy::result_large_err)]

use alang_lower::*;
use alang_store::Codebase;
use alang_syntax::parse_expr;
use alang_types::check_expr;

fn lowered(defs: &str, expr: &str) -> Program {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap();
    }
    let cx = c.eval_context().unwrap();
    let d = check_expr(cx.env(), &parse_expr(expr).unwrap()).unwrap();
    let p = lower(&c, &cx.convert(&d).unwrap()).unwrap();
    p.validate().unwrap();
    p
}

fn fun<'p>(p: &'p Program, name: &str) -> (FunId, &'p Fun) {
    let i = p
        .funs
        .iter()
        .position(|f| f.name == name)
        .unwrap_or_else(|| {
            panic!(
                "no `{name}` in {:?}",
                p.funs.iter().map(|f| &f.name).collect::<Vec<_>>()
            )
        });
    (i as FunId, &p.funs[i])
}

fn scalar_params(p: &Program, name: &str) -> Vec<bool> {
    let s = scalars(p);
    let (id, f) = fun(p, name);
    f.params.iter().map(|&v| s.get(id, v)).collect()
}

#[test]
fn a_counting_loop_is_all_scalars() {
    let p = lowered(
        "(def go (fn (i n acc) (if (>= i n) acc (go (+ i 1) n (+ acc i)))))",
        "(go 0 10 0)",
    );
    assert_eq!(scalar_params(&p, "go"), [true, true, true]);
    // Every inc and dec in `go` acts on a scalar.
    let s = scalars(&p);
    let (id, f) = fun(&p, "go");
    for st in f.blocks.iter().flat_map(|b| &b.stmts) {
        if let Stmt::Inc(v) | Stmt::Dec(v) = st {
            assert!(s.get(id, *v), "v{v} in {f:#?}");
        }
    }
}

#[test]
fn one_non_scalar_argument_makes_a_parameter_unknown() {
    let p = lowered("(def id (fn (x) x))", "(let ((a (id 1))) (id \"s\"))");
    assert_eq!(scalar_params(&p, "id"), [false]);
}

#[test]
fn nullary_constructors_are_not_scalars() {
    let p = lowered("(data E (X) (Y))\n(def f (fn (e) e))", "(f (X))");
    assert_eq!(scalar_params(&p, "f"), [false]);
}

#[test]
fn closure_parameters_are_unknown() {
    let p = lowered("(def ap (fn (g) (g 1)))", "(ap (fn (x) (+ x 1)))");
    let s = scalars(&p);
    let (i, f) = p
        .funs
        .iter()
        .enumerate()
        .find(|(_, f)| f.name.contains("/fn"))
        .unwrap();
    // The lambda escapes as a closure: whoever calls it chooses its argument.
    assert!(!s.get(i as FunId, f.params[1]));
}

#[test]
fn call_results_follow_the_callee() {
    let p = lowered(
        "(def sq (fn (x) (* x x)))\n(def name (fn (x) (show x)))",
        "(let ((a (sq 3)) (b (name 4))) (+ a (string-length b)))",
    );
    let s = scalars(&p);
    let (sq, _) = fun(&p, "sq");
    let (name, _) = fun(&p, "name");
    let calls: Vec<(FunId, bool)> = p.funs[p.entry as usize]
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .filter_map(|st| match st {
            Stmt::Let(v, Op::Call { fun, .. }) => Some((*fun, s.get(p.entry, *v))),
            _ => None,
        })
        .collect();
    assert!(
        calls.contains(&(sq, true)) && calls.contains(&(name, false)),
        "{calls:?}"
    );
}

#[test]
fn join_parameters_meet_their_jumps() {
    let p = lowered(
        "(def pick (fn (b) (let ((x (if b 1 2))) (+ x 1))))\n\
         (def word (fn (b) (let ((x (if b \"a\" \"b\"))) x)))",
        "(+ (pick true) (string-length (word false)))",
    );
    let s = scalars(&p);
    let joins = |name: &str| {
        let (id, f) = fun(&p, name);
        f.blocks
            .iter()
            .flat_map(|b| &b.params)
            .map(|&v| s.get(id, v))
            .collect::<Vec<_>>()
    };
    let (pick, word) = (joins("pick"), joins("word"));
    assert!(!pick.is_empty() && pick.iter().all(|&b| b), "{pick:?}");
    assert!(!word.is_empty() && word.iter().all(|&b| !b), "{word:?}");
}
