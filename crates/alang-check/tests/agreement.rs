//! The encoding-agreement suite (spec §8, plan A12): the trust base of `proved`. Every row is a
//! closed first-order term evaluated by the interpreter and by the solver; they must agree.
//! A disagreement is an encoder (or decoder) bug: fix the encoding, never the row.

use std::time::Duration;

use alang_check::generate::Gen;
use alang_check::rng::Rng;
use alang_check::smtval::CtorNames;
use alang_smt::{Answer, Query, Solver, decode, encode, mono};
use alang_store::{Codebase, EvalContext};
use alang_syntax::{INT_MAX, INT_MIN};
use alang_types::Ty;

const DEFS: &str = "(data (List a) (Nil) (Cons a (List a)))
(data Shape (Dot) (Circle Int) (Rect Int Int))
(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool)))
  (Add : (-> (Expr Int) (Expr Int) (Expr Int))) (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a))))
  (Same : (-> (Expr Int) (Expr Int) (Expr Bool))))
(def ev : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) b) ((Add x y) (+ (ev x) (ev y)))
  ((If c a b) (if (ev c) (ev a) (ev b))) ((Same x y) (eq (ev x) (ev y))))))
(def ev-int : (-> (Expr Int) Int) (fn (e) (match e ((Lit n) n) ((Add x y) (+ (ev-int x) (ev-int y))) ((If c a b) (if (ev c) (ev-int a) (ev-int b))))))
(data Tree (Node Int Forest))
(data Forest (FNil) (FCons Tree Forest))
(def tsize (fn (t) (match t ((Node _ f) (+ 1 (fsize f))))))
(def fsize (fn (f) (match f ((FNil) 0) ((FCons t r) (+ (tsize t) (fsize r))))))
(def is-even (fn (n) (match n ((Nil) true) ((Cons _ r) (is-odd r)))))
(def is-odd (fn (n) (match n ((Nil) false) ((Cons _ r) (is-even r)))))
(def second (fn (xs) (match xs ((Cons _ (Cons y _)) y) (_ -1))))
(def pick (fn (xs) (match xs ((Cons 0 _) 100) ((Cons _ (Cons -4611686018427387904 _)) 200) ((Cons n (Nil)) n) (_ 300))))
(def lits (fn (c b) (match c (#\\a (if b 1 2)) (#\\z 3) (_ (match b (true 4) (false 5))))))
(def order (fn (p) (match p ((Pair (Pair a b) (Cons c (Cons d _))) (- (- a b) (- c d))) (_ 0))))
(def abs (fn (x) (if (< x 0) (- 0 x) x)))
(def gcd (fn (a b) (if (eq b 0) (abs a) (gcd b (% a b)))))
(assume-total gcd)
(def safe-div (fn (a b) (if (eq b 0) 0 (/ a b))))
(data Flag (Off Unit) (On Unit Int))
(def base 40)
(def mid (+ base 1))
(def top (* mid 2))
(def fst (fn (p) (match p ((Pair a _) a))))
(data geo.Shape (geo.Circle Int) (geo.Square Int))
(def geo.mk (fn (n) (if (< n 0) (geo.Circle n) (geo.Square n))))
(def fold (fn (f acc xs) (match xs ((Nil) acc) ((Cons x r) (fold f (f acc x) r)))))
(def hmap (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons (f x) (hmap f r))))))
(def hkeyed (fn (key xs) (hmap (fn (x) (key x)) xs)))";

/// Rows: closed expressions. Int edges use INT_MIN = -4611686018427387904,
/// INT_MAX = 4611686018427387903. Chars are written as themselves (the reader has no
/// code-point escape), so the boundary rows splice them in with `\u{…}`.
const ROWS: &[&str] = &[
    // Int edges and wrapping
    "4611686018427387903",
    "-4611686018427387904",
    "(+ 4611686018427387903 1)",
    "(- -4611686018427387904 1)",
    "(- 0 -4611686018427387904)",
    "(* 4611686018427387903 2)",
    "(* -4611686018427387904 -1)",
    "(* 3037000499 3037000499)",
    "(* 2147483648 2147483648)",
    "(* -4611686018427387904 2)",
    "(* 4611686018427387903 4611686018427387903)",
    "(* -3 5)",
    // / and % in every sign combination, and the overflow case
    "(/ 7 2)",
    "(/ -7 2)",
    "(/ 7 -2)",
    "(/ -7 -2)",
    "(% 7 2)",
    "(% -7 2)",
    "(% 7 -2)",
    "(% -7 -2)",
    "(/ -4611686018427387904 -1)",
    "(% -4611686018427387904 -1)",
    "(/ -4611686018427387904 1)",
    "(/ -4611686018427387904 2)",
    "(% -4611686018427387904 3)",
    "(/ 4611686018427387903 -1)",
    "(/ 4611686018427387903 -4611686018427387904)",
    "(% 4611686018427387903 -4611686018427387904)",
    "(/ -4611686018427387904 -4611686018427387904)",
    "(/ 0 -5)",
    "(% 0 -5)",
    "(/ 6 3)",
    "(% -6 3)",
    "(< -4611686018427387904 4611686018427387903)",
    "(< 4611686018427387903 -4611686018427387904)",
    "(<= -1 -1)",
    "(> -1 -4611686018427387904)",
    "(>= -1 0)",
    "(compare -4611686018427387904 4611686018427387903)",
    "(compare -1 0)",
    "(compare 7 7)",
    // Char bounds and unsigned compare
    "(char->int #\\a)",
    "(char->int (the Char #\\\u{10FFFF}))",
    "(char->int #\\\u{D7FF})",
    "(char->int #\\\u{E000})",
    "(char->int #\\\u{0})",
    "(compare #\\a #\\b)",
    "(compare #\\\u{E000} #\\\u{D7FF})",
    "(compare #\\\u{10FFFF} #\\a)",
    "(compare #\\\u{0} #\\\u{10FFFF})",
    "(< (char->int #\\\u{10FFFF}) 0)",
    "#\\\u{10FFFF}",
    "#\\\u{E000}",
    "(eq #\\\u{D7FF} #\\\u{E000})",
    // int->char (V5.1 item 1) at the scalar-value edges
    "(int->char 97)",
    "(int->char 1114111)",
    "(int->char 55295)",
    "(int->char 57344)",
    "(char->int (int->char 0))",
    // Bool and Unit
    "(compare false true)",
    "(compare true false)",
    "(compare true true)",
    "(compare unit unit)",
    "(eq unit unit)",
    "(not (eq true false))",
    "unit",
    // ADTs, nested and literal patterns, binder order
    "(match (Cons 1 (Cons 2 (Nil))) ((Cons a (Cons b _)) (- a b)) (_ 0))",
    "(match (Cons 1 (Cons 2 (Cons 3 (Nil)))) ((Cons a (Cons b (Cons c _))) (- (- a b) c)) (_ 0))",
    "(second (Cons 1 (Nil)))",
    "(second (Cons 1 (Cons 2 (Nil))))",
    "(match (Rect 3 4) ((Dot) 0) ((Circle r) r) ((Rect w h) (- w h)))",
    "(match (Circle 3) ((Rect w h) (- w h)) (_ 9))",
    "(match (Pair 3 4) ((Pair a b) (- a b)))",
    "(order (Pair (Pair 10 3) (Cons 5 (Cons 1 (Nil)))))",
    "(order (Pair (Pair 10 3) (Cons 5 (Nil))))",
    "(pick (Cons 0 (Cons -4611686018427387904 (Nil))))",
    "(pick (Cons 7 (Cons -4611686018427387904 (Nil))))",
    "(pick (Cons 7 (Nil)))",
    "(pick (Cons 7 (Cons 4611686018427387903 (Nil))))",
    "(pick (Nil))",
    "(lits #\\a true)",
    "(lits #\\a false)",
    "(lits #\\z true)",
    "(lits #\\q true)",
    "(lits #\\q false)",
    "(match 5 (0 1) (5 2) (_ 3))",
    "(match -4611686018427387904 (-4611686018427387904 1) (_ 2))",
    "(match (Some (Some 3)) ((Some (None)) 1) ((Some (Some n)) n) ((None) 0))",
    "(match (Cons unit (Nil)) ((Cons unit (Nil)) 1) (_ 2))",
    // GADTs, including instances that drop constructors
    "(ev (If (Same (Lit 1) (Add (Lit 0) (Lit 1))) (Add (Lit 40) (Lit 2)) (Lit 0)))",
    "(ev (Same (Lit 1) (Lit 2)))",
    "(ev (If (BoolE false) (BoolE false) (Same (Lit 3) (Lit 3))))",
    "(ev-int (If (Same (Lit 2) (Lit 2)) (Lit 7) (Lit 8)))",
    "(ev-int (Add (Lit 4611686018427387903) (Lit 1)))",
    "(If (BoolE true) (Lit 1) (Lit 2))",
    // eq / compare on nested data, in constructor declaration order
    "(compare (Circle 5) (Rect 0 0))",
    "(compare (Rect 1 9) (Rect 2 0))",
    "(compare (Rect 2 0) (Rect 1 9))",
    "(compare (Rect 1 9) (Rect 1 10))",
    "(compare (Dot) (Circle 0))",
    "(compare (Rect 0 0) (Dot))",
    "(compare (Circle -1) (Circle 1))",
    "(compare (Cons 1 (Nil)) (Cons 1 (Cons 0 (Nil))))",
    "(compare (Cons -1 (Nil)) (Cons 1 (Nil)))",
    "(compare (Nil) (Cons 1 (Nil)))",
    "(compare (Cons -4611686018427387904 (Nil)) (Cons 4611686018427387903 (Nil)))",
    "(eq (Cons (Pair 1 #\\x) (Nil)) (Cons (Pair 1 #\\x) (Nil)))",
    "(eq (Cons (Pair 1 #\\x) (Nil)) (Cons (Pair 1 #\\y) (Nil)))",
    "(compare (Pair 1 #\\x) (Pair 1 #\\y))",
    "(compare (Pair 2 #\\a) (Pair 1 #\\z))",
    "(compare (Pair #\\\u{10FFFF} 0) (Pair #\\a 0))",
    "(compare (Some 0) (None))",
    "(compare (None) (Some 0))",
    "(compare (Some false) (Some true))",
    "(eq (Some (Cons 1 (Nil))) (Some (Cons 1 (Nil))))",
    "(compare (Node 1 (FCons (Node 2 (FNil)) (FNil))) (Node 1 (FNil)))",
    "(compare (Node 1 (FNil)) (Node 0 (FCons (Node 2 (FNil)) (FNil))))",
    "(eq (Node 1 (FCons (Node 2 (FNil)) (FNil))) (Node 1 (FCons (Node 2 (FNil)) (FNil))))",
    // mutual recursion (functions and data)
    "(tsize (Node 1 (FCons (Node 2 (FNil)) (FCons (Node 3 (FNil)) (FNil)))))",
    "(is-even (Cons 1 (Cons 2 (Cons 3 (Nil)))))",
    "(is-odd (Cons 1 (Cons 2 (Cons 3 (Nil)))))",
    "(is-even (Nil))",
    // let, if, values out
    "(let ((x 5) (y (* x x))) (if (> y 20) (Cons y (Nil)) (Nil)))",
    "(let ((x 1)) (let ((x 2) (y x)) (- x y)))",
    "(Pair (Cons #\\z (Nil)) (Some unit))",
    "(Cons (Pair -4611686018427387904 #\\\u{10FFFF}) (Nil))",
    "(Node 1 (FCons (Node 2 (FNil)) (FNil)))",
    // division under definedness (S-6): std's gcd, abs and a guarded division
    "(gcd 12 18)",
    "(gcd -12 18)",
    "(gcd 12 -18)",
    "(gcd 0 0)",
    "(gcd -4611686018427387904 0)",
    "(gcd -4611686018427387904 -1)",
    "(gcd 4611686018427387903 -4611686018427387904)",
    "(abs -4611686018427387904)",
    "(safe-div -4611686018427387904 -1)",
    "(safe-div 7 0)",
    "(safe-div -7 2)",
    "(% (safe-div 9 2) -3)",
    // compare and eq on GADT values
    "(compare (Lit 1) (Add (Lit 0) (Lit 0)))",
    "(compare (Add (Lit 2) (Lit 0)) (Add (Lit 1) (Lit 9)))",
    "(compare (BoolE true) (Same (Lit 0) (Lit 0)))",
    "(compare (If (BoolE true) (Lit 1) (Lit 2)) (If (BoolE true) (Lit 1) (Lit 3)))",
    "(eq (Add (Lit 1) (Lit 2)) (Add (Lit 1) (Lit 2)))",
    "(eq (Same (Lit 1) (Lit 2)) (Same (Lit 2) (Lit 1)))",
    // compare on data with Unit fields
    "(compare (Off unit) (On unit 0))",
    "(compare (On unit 3) (On unit 2))",
    "(compare (Off unit) (Off unit))",
    "(compare (Pair unit 1) (Pair unit 2))",
    "(eq (On unit 1) (On unit 1))",
    // a CAF chain
    "top",
    "(+ top mid)",
    // a polymorphic function at two instances in one term
    "(+ (fst (Pair 1 #\\a)) (char->int (fst (Pair #\\b true))))",
    "(if (fst (Pair true 0)) (fst (Pair 5 unit)) 0)",
    // a namespaced type, with scalar results (its shown constructors are env names)
    "(compare (geo.mk 7) (geo.mk 6))",
    "(compare (geo.mk -1) (geo.mk 1))",
    "(eq (geo.mk 3) (geo.mk 3))",
    "(match (geo.mk -5) ((geo.Circle r) r) ((geo.Square s) (* s 10)))",
    // V5.1 P-1: known function arguments (builtins, named functions, lambdas with captures)
    "(fold + 0 (Cons 1 (Cons 2 (Cons 3 (Nil)))))",
    "(fold (fn (a x) (- a x)) 10 (Cons 1 (Cons 2 (Nil))))",
    "(let ((k 7)) (hmap (fn (x) (* x k)) (Cons 1 (Cons -2 (Nil)))))",
    "(fold (fn (a x) (if (< a x) x a)) -4611686018427387904 (Cons 3 (Cons 9 (Cons -1 (Nil)))))",
    "(hmap abs (Cons -4611686018427387904 (Nil)))",
    "(fold (fn (a x) (+ a (safe-div 100 x))) 0 (Cons 0 (Cons 7 (Nil))))",
    // two captures, in a non-commutative order
    "(let ((k 7)) (let ((j 2)) (hmap (fn (x) (- (* x k) j)) (Cons 1 (Cons 20 (Nil))))))",
    "(let ((j 2)) (match (Cons 5 (Nil)) ((Cons k _) (fold (fn (a x) (- (- a k) (* x j))) 100 (Cons 1 (Cons 3 (Nil))))) (_ 0)))",
    // a lambda inside a copy captures the copy's lambda, which captured `k`
    "(let ((k 5)) (hkeyed (fn (x) (- x k)) (Cons 1 (Cons 9 (Nil)))))",
    "(hkeyed abs (Cons -3 (Nil)))",
    // a let and a match inside a lambda, over its capture
    "(let ((k 3)) (hmap (fn (x) (let ((y (+ x k))) (* y k))) (Cons 1 (Nil))))",
    "(let ((k 3)) (hmap (fn (x) (match (Cons x (Nil)) ((Cons h _) (- h k)) (_ 0))) (Cons 4 (Nil))))",
    // a lambda nested in a lambda argument, capturing the outer one's parameter
    "(hmap (fn (x) (fold (fn (a y) (+ a (* x y))) 0 (Cons 1 (Cons 2 (Nil))))) (Cons 3 (Cons 4 (Nil))))",
    // two literals that lift to the same code share it, each call passing its own capture
    "(let ((k 1)) (let ((j 10)) (+ (fold (fn (a x) (+ a k)) 0 (Cons 5 (Nil))) (* 100 (fold (fn (a x) (+ a j)) 0 (Cons 5 (Nil)))))))",
];

/// Generous: these queries are easy, the limit only guards against a hang under load.
const EASY: Duration = Duration::from_secs(30);

fn codebase() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(DEFS).unwrap_or_else(|d| panic!("{d:?}"));
    c
}

/// What every row needs: the codebase, its environment, and its constructor names.
struct Env {
    c: Codebase,
    cx: EvalContext,
    names: CtorNames,
}

impl Env {
    fn new() -> Env {
        let c = codebase();
        let cx = c.eval_context().unwrap_or_else(|e| panic!("{e:?}"));
        let names = CtorNames::new(&cx);
        Env { c, cx, names }
    }
}

fn interp(c: &Codebase, src: &str) -> String {
    let r = alang_interp::eval(c, src, &alang_interp::Config::default())
        .unwrap_or_else(|d| panic!("{src}: {d:?}"));
    match r.outcome {
        alang_interp::EvalOutcome::Value(v) => v,
        o => panic!("{src}: {o:?}"),
    }
}

/// The closed expression `src`, monomorphised and encoded. The front end mirrors
/// `alang_interp::eval`'s (`prepare_eval`): parse, resolve, check, convert.
fn program(env: &Env, src: &str) -> (mono::Program, encode::Encoded) {
    let (directives, e) = alang_syntax::parse_eval(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let e = env
        .cx
        .resolve_expr(&directives, &e)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let checked = env
        .cx
        .check_expr(&e)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let def = env
        .cx
        .convert(&checked)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let p = mono::closed(&env.c, &def)
        .unwrap_or_else(|n| panic!("{src}: not in the fragment: {}", n.0));
    let enc = encode::encode(&p, Default::default());
    (p, enc)
}

/// Evaluates `src` in the interpreter and in the solver. `Err` describes a disagreement: the
/// row, both texts, the solver's raw value and the encoding.
fn agree(env: &Env, s: &mut Solver, src: &str) -> Result<(), String> {
    let want = interp(&env.c, src);
    let (p, enc) = program(env, src);
    let report = |what: String, raw: Option<&alang_smt::Sexp>| {
        let raw = raw.map_or_else(|| "-".to_string(), |r| r.to_string());
        format!(
            "row {src}: {what}\n  interpreter: {want}\n  solver value: {raw}\n  encoding:\n{}",
            enc.decls
        )
    };
    let r = s.query(
        &Query {
            script: enc.decls.clone(),
            values: vec![enc.entry.clone()],
        },
        EASY,
    );
    let raw = match (&r.answer, r.values.as_deref()) {
        (Answer::Sat, Some([v])) => v,
        _ => return Err(report(format!("answer {:?}", r.answer), None)),
    };
    let text = decode::decode(&p, &enc, &p.ret, raw)
        .and_then(|v| env.names.to_val(&v))
        .map_err(|m| report(format!("cannot decode: {m}"), Some(raw)))?
        .source();
    if text != want {
        return Err(report(format!("solver says {text}"), Some(raw)));
    }
    if p.ret == mono::MTy::Bool {
        // The solver's reasoning, not only its evaluator, agrees with the interpreter (A12).
        let r = s.query(
            &Query {
                script: format!("{}(assert (not (= {} {want})))\n", enc.decls, enc.entry),
                values: vec![],
            },
            EASY,
        );
        if r.answer != Answer::Unsat {
            return Err(report(
                format!("(not (= prop {want})) is {:?}, not unsat", r.answer),
                Some(raw),
            ));
        }
    }
    Ok(())
}

/// Runs every row and fails listing every disagreement.
fn all_agree(env: &Env, s: &mut Solver, rows: impl IntoIterator<Item = String>) {
    let mut failures = Vec::new();
    let mut n = 0;
    for row in rows {
        n += 1;
        if let Err(m) = agree(env, s, &row) {
            failures.push(m);
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {n} rows disagree:\n\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}

#[test]
fn interpreter_and_solver_agree_on_the_corpus() {
    let Some(spec) = alang_smt::test_solver() else {
        return;
    };
    alang_smt::on_stack(move || {
        let mut s = Solver::start(&spec).unwrap_or_else(|e| panic!("{e}"));
        let env = Env::new();
        all_agree(&env, &mut s, ROWS.iter().map(|r| r.to_string()));
    });
}

/// Checks every obligation of every row is `unsat` (the rows never divide by zero and pass
/// `int->char` only scalar values), failing with each one that is not; returns how many
/// there were.
fn all_defined<'r>(env: &Env, s: &mut Solver, rows: impl IntoIterator<Item = &'r str>) -> usize {
    let mut failures = Vec::new();
    let mut sites = 0;
    for row in rows {
        let (p, enc) = program(env, row);
        for o in alang_smt::query::definedness(&p, &enc) {
            sites += 1;
            let r = s.query(&o.query, EASY);
            if r.answer != Answer::Unsat {
                failures.push(format!(
                    "row {row}: site {} is {:?}",
                    p.sites[o.site].path, r.answer
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    sites
}

/// Every row's obligation sites are safe (A1, V5.1 item 1): the rows never divide by zero and
/// pass `int->char` only scalar values, so each obligation is `unsat`. That the rows' sites
/// (and those of gcd and safe-div, which they reach) are checked at all is asserted too.
#[test]
fn every_corpus_site_is_proved_defined() {
    let Some(spec) = alang_smt::test_solver() else {
        return;
    };
    alang_smt::on_stack(move || {
        let mut s = Solver::start(&spec).unwrap_or_else(|e| panic!("{e}"));
        let env = Env::new();
        let sites = all_defined(&env, &mut s, ROWS.iter().copied());
        assert!(sites >= 39, "only {sites} sites");
        // and a closed division by zero is caught
        let (p, enc) = program(&env, "(+ 1 (/ 1 (- 2 (* 2 1))))");
        let os = alang_smt::query::definedness(&p, &enc);
        assert_eq!(os.len(), 1);
        assert_eq!(s.query(&os[0].query, EASY).answer, Answer::Sat);
        // and so is each kind of closed invalid int->char, and none of its valid edges
        for (n, want) in [
            ("-1", Answer::Sat),
            ("-4611686018427387904", Answer::Sat),
            ("55296", Answer::Sat),
            ("57343", Answer::Sat),
            ("1114112", Answer::Sat),
            ("4611686018427387903", Answer::Sat),
            ("0", Answer::Unsat),
            ("55295", Answer::Unsat),
            ("57344", Answer::Unsat),
            ("1114111", Answer::Unsat),
        ] {
            // `(+ 0 n)`, not `n`: a compound argument, so the obligation let-binds it
            // (`not_scalar`'s let path).
            let (p, enc) = program(&env, &format!("(char->int (int->char (+ 0 {n})))"));
            let os = alang_smt::query::definedness(&p, &enc);
            assert_eq!(os.len(), 1, "{n}");
            assert_eq!(s.query(&os[0].query, EASY).answer, want, "{n}");
        }
    });
}

/// `name`'s type `args…`.
fn con(name: &str, args: Vec<Ty>) -> Ty {
    Ty::Con(name.into(), args)
}

#[test]
fn interpreter_and_solver_agree_on_generated_inputs() {
    let Some(spec) = alang_smt::test_solver() else {
        return;
    };
    alang_smt::on_stack(move || {
        let mut s = Solver::start(&spec).unwrap_or_else(|e| panic!("{e}"));
        let env = Env::new();
        let list_pair = con("List", vec![con("Pair", vec![Ty::int(), Ty::char()])]);
        let shape = con("Shape", vec![]);
        let option_bool = con("Option", vec![Ty::bool()]);
        let tree = con("Tree", vec![]);
        let list_int = con("List", vec![Ty::int()]);
        let int = Ty::int();
        let roots = [&list_pair, &shape, &option_bool, &tree, &list_int, &int].map(Ty::clone);
        let g = Gen::new(env.cx.env(), env.cx.resolver(), &roots);
        // `n` values of type `t` from seed `i`, as source.
        let gen_args = |t: &Ty, n: usize, i: u64| -> Vec<String> {
            let mut rng = Rng::new(i);
            (0..n)
                .map(|k| {
                    let size = ((i as u32) * 7 + k as u32) % 31;
                    g.value(&mut rng, t, size)
                        .unwrap_or_else(|e| panic!("generating {t:?}: {e}"))
                        .source()
                })
                .collect()
        };
        let mut rows = Vec::new();
        // Structural compare and eq on generated data.
        for t in [&list_pair, &shape, &option_bool, &tree] {
            for i in 0..64 {
                let ab = gen_args(t, 2, i);
                rows.push(format!("(compare {} {})", ab[0], ab[1]));
                rows.push(format!("(eq {} {})", ab[0], ab[1]));
                // A value against itself: equal, compare 0.
                rows.push(format!("(compare {} {})", ab[0], ab[0]));
            }
        }
        // Int arithmetic on generated Ints and on every pair of edge values.
        let int_rows = |a: &str, b: &str| {
            let mut rows: Vec<String> = ["+", "-", "*", "<", "<=", ">", ">="]
                .iter()
                .map(|op| format!("({op} {a} {b})"))
                .collect();
            if b != "0" {
                rows.push(format!("(/ {a} {b})"));
                rows.push(format!("(% {a} {b})"));
            }
            rows
        };
        for i in 0..64 {
            let ab = gen_args(&int, 2, i);
            rows.extend(int_rows(&ab[0], &ab[1]));
        }
        let edges = [INT_MIN, INT_MIN + 1, -2, -1, 0, 1, 2, INT_MAX - 1, INT_MAX];
        for a in edges {
            for b in edges {
                rows.extend(int_rows(&a.to_string(), &b.to_string()));
            }
        }
        // Recursive functions on generated data.
        for i in 0..64 {
            let t = gen_args(&tree, 1, i);
            rows.push(format!("(tsize {})", t[0]));
            let xs = gen_args(&list_int, 1, i);
            rows.push(format!("(is-even {})", xs[0]));
            rows.push(format!("(second {})", xs[0]));
        }
        all_agree(&env, &mut s, rows.iter().cloned());
        // The generated divisions skip a zero divisor, so each is proved defined.
        let sites = all_defined(&env, &mut s, rows.iter().map(String::as_str));
        assert!(sites >= 2 * 81, "only {sites} sites");
    });
}

/// Whether the solver proves `(= TERM expected)`, i.e. `(not …)` is `unsat`, over `decls`.
fn holds(s: &mut Solver, decls: &str, term: &str, expected: bool) {
    let r = s.query(
        &Query {
            script: format!("{decls}(assert (not (= {term} {expected})))\n"),
            values: vec![],
        },
        EASY,
    );
    assert_eq!(r.answer, Answer::Unsat, "{term} should be {expected}");
}

/// A10's validity predicates, checked by the solver itself on constants built in SMT: the
/// encoder's Char bound and surrogate gap, and a data predicate over its fields.
#[test]
fn the_solver_agrees_on_char_validity() {
    let Some(spec) = alang_smt::test_solver() else {
        return;
    };
    alang_smt::on_stack(move || {
        let mut s = Solver::start(&spec).unwrap_or_else(|e| panic!("{e}"));
        let env = Env::new();
        let (p, enc) = program(&env, "(Cons #\\a (Nil))");
        let valid_char = enc.valid(&mono::MTy::Char).unwrap();
        let ch = |n: u32| format!("(_ bv{n} 21)");
        for n in [0xD800, 0xDFFF, 0x110000, 0x1FFFFF] {
            holds(
                &mut s,
                &enc.decls,
                &format!("({valid_char} {})", ch(n)),
                false,
            );
        }
        for n in [0, 0xD7FF, 0xE000, 0x10FFFF] {
            holds(
                &mut s,
                &enc.decls,
                &format!("({valid_char} {})", ch(n)),
                true,
            );
        }
        // `valid:List<Char>` looks inside the list.
        let mono::MTy::Data(d) = p.ret else {
            panic!("{:?}", p.ret)
        };
        let valid_list = enc.valid(&p.ret).unwrap();
        let (_, ctors) = &enc.data_names[d];
        let pos = |name: &str| {
            p.datas[d]
                .ctors
                .iter()
                .position(|c| c.name == name)
                .unwrap()
        };
        let sym = |name: &str| encode::symbol(&ctors[pos(name)]);
        let list = |cs: &[u32]| {
            cs.iter().rev().fold(sym("Nil"), |rest, &n| {
                format!("({} {} {rest})", sym("Cons"), ch(n))
            })
        };
        for (cs, ok) in [
            (&[][..], true),
            (&[0x61, 0x10FFFF, 0][..], true),
            (&[0x61, 0xD800][..], false),
            (&[0x110000][..], false),
        ] {
            holds(
                &mut s,
                &enc.decls,
                &format!("({valid_list} {})", list(cs)),
                ok,
            );
        }
    });
}
