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

/// Every `Let` of `op`'s kind in the program, with whether it is claimed scalar.
fn lets(p: &Program, pick: impl Fn(&Op) -> bool) -> Vec<bool> {
    let s = scalars(p);
    p.funs
        .iter()
        .enumerate()
        .flat_map(|(i, f)| {
            f.blocks
                .iter()
                .flat_map(|b| &b.stmts)
                .map(move |st| (i as FunId, st))
        })
        .filter_map(|(i, st)| match st {
            Stmt::Let(v, op) if pick(op) => Some(s.get(i, *v)),
            _ => None,
        })
        .collect()
}

#[test]
fn canonical_functions_have_unknown_parameters() {
    let p = lowered(
        "(data D (canonical-via d-rep) (D Int))\n(def d-rep (fn (d) (match d ((D n) (bit-and n 1)))))",
        "(eq (D 1) (D 3))",
    );
    assert!(!p.canon.is_empty());
    let s = scalars(&p);
    for c in &p.canon {
        let f = &p.funs[c.fun as usize];
        // The runtime enters it from `eq`, `compare`, `hash` and `show`, not through a call.
        assert!(
            f.params.iter().all(|&v| !s.get(c.fun, v)),
            "{}: {f:#?}",
            f.name
        );
    }
}

#[test]
fn handle_and_perform_results_are_never_scalar() {
    let p = lowered(
        "(effect Ask (ask : (-> Int)))\n(def twice (fn () (+ (ask) (ask))))",
        "(handle (+ (twice) 1) (ask (k) (k 20)))",
    );
    let handles = lets(&p, |op| matches!(op, Op::Handle { .. }));
    let performs = lets(&p, |op| matches!(op, Op::Perform { .. }));
    assert!(
        !handles.is_empty() && handles.iter().all(|&b| !b),
        "{handles:?}"
    );
    assert!(
        !performs.is_empty() && performs.iter().all(|&b| !b),
        "{performs:?}"
    );
}

#[test]
fn tail_calls_pass_on_the_callee_s_return() {
    let p = lowered(
        "(def sq (fn (x) (* x x)))\n(def via (fn (x) (sq x)))\n\
         (def name (fn (x) (show x)))\n(def via-name (fn (x) (name x)))",
        "(let ((a (via 3)) (b (via-name 4))) (+ a (string-length b)))",
    );
    for f in ["via", "via-name"] {
        let (_, fun) = fun(&p, f);
        assert!(
            fun.blocks
                .iter()
                .any(|b| matches!(b.term, Term::TailCall { .. })),
            "{f} should end in a tail call: {fun:#?}"
        );
    }
    let s = scalars(&p);
    let (via, _) = fun(&p, "via");
    let (via_name, _) = fun(&p, "via-name");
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
        calls.contains(&(via, true)) && calls.contains(&(via_name, false)),
        "{calls:?}"
    );
}

#[test]
fn mutual_recursion_keeps_int_parameters_and_drops_mixed_ones() {
    let p = lowered(
        "(def ev (fn (n) (if (<= n 0) true (od (- n 1)))))\n\
         (def od (fn (n) (if (<= n 0) false (ev (- n 1)))))\n\
         (def keep (fn (x n) (if (<= n 0) x (pass x (- n 1)))))\n\
         (def pass (fn (x n) (keep x (- n 1))))",
        "(if (ev 10) (string-length (keep \"s\" 3)) 0)",
    );
    assert_eq!(scalar_params(&p, "ev"), [true]);
    assert_eq!(scalar_params(&p, "od"), [true]);
    // `x` is a String from the outside call; `n` stays an Int around the cycle.
    assert_eq!(scalar_params(&p, "keep"), [false, true]);
    assert_eq!(scalar_params(&p, "pass"), [false, true]);
}

/// Whether each `array-get` result in `name` is claimed scalar.
fn array_gets(p: &Program, name: &str) -> Vec<bool> {
    let s = scalars(p);
    let (id, f) = fun(p, name);
    f.blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .filter_map(|st| match st {
            Stmt::Let(
                v,
                Op::Prim {
                    prim: Prim::ArrayGet,
                    ..
                },
            ) => Some(s.get(id, *v)),
            _ => None,
        })
        .collect()
}

/// P3: an `array-get` of an Int, Bool or Char element is a scalar by its type; one of a String or
/// of an unknown element type is not.
#[test]
fn array_get_results_follow_the_element_type() {
    let p = lowered(
        "(def gi (fn (a) (+ 1 (array-get 0 a))))\n(def gb (fn (a) (if (array-get 0 a) 1 0)))\n\
         (def gs (fn (a) (string-append \"\" (array-get 0 a))))\n\
         (def gp (fn (a i) (array-get i a)))\n(def gc (fn (a) (char->int (array-get 0 a))))",
        "(let ((x (gi (array-new 1 0))) (y (gb (array-new 1 true))) \
           (z (gs (array-new 1 \"s\"))) (w (gp (array-new 1 0) 0)) \
           (v (gc (array-new 1 #\\a)))) unit)",
    );
    assert_eq!(array_gets(&p, "gi"), [true]);
    assert_eq!(array_gets(&p, "gb"), [true]);
    assert_eq!(array_gets(&p, "gs"), [false]);
    assert_eq!(array_gets(&p, "gp"), [false]);
    assert_eq!(array_gets(&p, "gc"), [true]);
}
