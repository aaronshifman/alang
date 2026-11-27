//! The SMT-LIB2 encoding (A7–A10): deterministic text that the solver accepts.

use std::time::Duration;

use alang_smt::encode::{self, Options};
use alang_smt::mono::{self, NotAttempted};
use alang_smt::{Answer, Query, Solver, SolverSpec};
use alang_store::Codebase;

const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))";

/// About a dozen laws covering every encoding rule.
const CORPUS_LAWS: &str = "(data Tree (Node Int Forest))
(data Forest (FNil) (FCons Tree Forest))
(def tsize (fn (t) (match t ((Node _ f) (+ 1 (fsize f))))))
(def fsize (fn (f) (match f ((FNil) 0) ((FCons t r) (+ (tsize t) (fsize r))))))
(def cmp-pc : (-> (List (Pair Int Char)) (List (Pair Int Char)) Int) (fn (a b) (compare a b)))
(def limit 100)
(def second (fn (xs) (match xs ((Cons _ (Cons y _)) y) (_ -1))))
(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool)))
  (Add : (-> (Expr Int) (Expr Int) (Expr Int))) (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))))
(def ev : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) b) ((Add x y) (+ (ev x) (ev y))) ((If c a b) (if (ev c) (ev a) (ev b))))))
(data Z)
(data (S n))
(data (Vec n a) (VNil : (forall (a) (Vec Z a))) (VCons : (forall (n a) (-> a (Vec n a) (Vec (S n) a)))))
(def vhead : (forall (n a) (-> (Vec (S n) a) a)) (fn (v) (match v ((VCons x _) x))))
(def classify (fn (n) (match n (0 #\\z) (1 #\\o) (_ #\\m))))
(law len-append (fn (a b) (eq (length (append a b)) (+ (length a) (length b)))))
(law c (fn (c) (eq (char->int c) (char->int c))))
(law tree-size (fn (t) (> (tsize t) 0)))
(law cmp-antisym (fn (xs ys) (eq (cmp-pc xs ys) (- 0 (cmp-pc ys xs)))))
(law under-limit (fn (n) (if (< n limit) (< n 100) (>= n limit))))
(law nested (fn (a b) (eq (second (Cons a (Cons b (Nil)))) b)))
(law ev-int (fn (e) (eq (ev (Add e (Lit 0))) (+ (ev e) 0))))
(law div-mod (fn (a b) (if (eq b 0) true (eq (+ (* (/ a b) b) (% a b)) a))))
(law vh (fn (x) (eq (vhead (VCons x (VNil))) x)))
(law units (fn (u) (eq (compare u unit) 0)))
(law bools (fn (a b) (eq (compare (not a) (not b)) (compare b a))))
(law lets (fn (n) (let ((m (+ n 1)) (k (* m 2))) (eq (- k 2) (* n 2)))))
(law chars (fn (n) (eq (compare (classify n) (classify n)) 0)))
(def cmp-tree : (-> Tree Tree Int) (fn (a b) (compare a b)))
(law tree-cmp (fn (s t) (eq (cmp-tree s t) (- 0 (cmp-tree t s)))))
(law tree-typed (fn (t) (eq (tsize t) (tsize t))))";

fn cb(extra: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    if !extra.is_empty() {
        c.define(extra).unwrap_or_else(|d| panic!("{d:?}"));
    }
    c
}

fn attempt(c: &Codebase, law: &str) -> Result<mono::Program, NotAttempted> {
    let p = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == law)
        .unwrap();
    let imp = match c.implementation(&p).unwrap() {
        alang_store::Implementation::Term(m) => Some(m),
        _ => None,
    };
    mono::property(c, p.member, &p.name, imp)
}

/// A query whose solving takes seconds: factoring a 62-bit semiprime by bit-blasting.
const HARD: &str = "(declare-const |ha| (_ BitVec 63)) (declare-const |hb| (_ BitVec 63))
(assert (= (bvmul |ha| |hb|) (_ bv4611685975477714963 63)))
(assert (bvult (_ bv1 63) |ha|)) (assert (bvult (_ bv1 63) |hb|))
(assert (bvult |ha| (_ bv4294967296 63))) (assert (bvult |hb| (_ bv4294967296 63)))\n";

/// Generous: these queries are easy, the limit only guards against a hang under load.
const EASY: Duration = Duration::from_secs(30);

#[test]
fn encoding_is_byte_identical_across_runs() {
    alang_smt::on_stack(|| {
        let c =
            cb("(law len-append (fn (a b) (eq (length (append a b)) (+ (length a) (length b)))))");
        let p = attempt(&c, "len-append").unwrap();
        let o = Options::default();
        assert_eq!(encode::encode(&p, o).decls, encode::encode(&p, o).decls);
        let q = attempt(&c, "len-append").unwrap();
        assert_eq!(encode::encode(&p, o).decls, encode::encode(&q, o).decls);
    });
}

#[test]
fn names_are_quoted_and_escaped() {
    assert_eq!(encode::symbol("a|b\\c"), "|a%7Cb%5Cc|");
}

#[test]
fn the_shape_of_an_encoding() {
    alang_smt::on_stack(|| {
        let c =
            cb("(law len-append (fn (a b) (eq (length (append a b)) (+ (length a) (length b)))))");
        let p = attempt(&c, "len-append").unwrap();
        let e = encode::encode(&p, Options::default());
        let d = &e.decls;
        assert!(
            d.starts_with("(declare-datatypes ((|T:Unit| 0)) (((|unit|))))\n"),
            "{d}"
        );
        assert!(
            d.contains(
                "(declare-datatypes ((|T:List<Int>| 0)) (((|T:List<Int>.Nil|) (|T:List<Int>.Cons| \
                 (|T:List<Int>.Cons.0| (_ BitVec 63)) (|T:List<Int>.Cons.1| |T:List<Int>|)))))"
            ),
            "{d}"
        );
        assert!(
            d.contains("(define-fun-rec |f:length<Int>| ((|p0| |T:List<Int>|)) (_ BitVec 63) ")
        );
        assert!(d.contains("((_ is |T:List<Int>.Nil|) |l0|)"), "{d}");
        assert!(d.contains("(define-fun |prop| ((|x0| |T:List<Int>|) (|x1| |T:List<Int>|)) Bool "));
        assert!(
            d.contains("(define-fun |valid:Char| "),
            "always emitted: {d}"
        );
        assert!(!d.contains("|valid:T:"), "no Char in List<Int>: {d}");
        assert_eq!(e.entry, "|prop|");
        assert_eq!(e.inputs, vec![("|T:List<Int>|".to_string(), None); 2]);
        let list = p
            .datas
            .iter()
            .position(|d| d.display == "List<Int>")
            .unwrap();
        assert_eq!(
            e.data_names[list],
            (
                "T:List<Int>".to_string(),
                vec![
                    "T:List<Int>.Nil".to_string(),
                    "T:List<Int>.Cons".to_string()
                ]
            )
        );
        // The sabotaged encoding differs only in `+`.
        let s = encode::encode(&p, Options { sabotage: true }).decls;
        assert_ne!(&s, d);
        assert_eq!(s.replace("bvsub", "bvadd"), d.replace("bvsub", "bvadd"));
    });
}

#[test]
fn the_printer_reproduces_every_body() {
    alang_smt::on_stack(|| {
        let c = cb(CORPUS_LAWS);
        for prop in c.props().unwrap() {
            let p = attempt(&c, &prop.name).unwrap();
            let e = encode::encode(&p, Options::default());
            for (f, fun) in p.funs.iter().enumerate() {
                let body = e.printer(Some(f)).expr(&fun.body);
                assert!(e.decls.contains(&body), "{}: {body}", fun.display);
            }
            let body = e.printer(None).expr(&p.body);
            assert!(
                e.decls.contains(&format!("{body})\n")),
                "{}: {body}",
                prop.name
            );
        }
    });
}

#[test]
fn literals_compare_and_chars() {
    alang_smt::on_stack(|| {
        let c = cb("(def big (fn (n) (+ n -1)))
(law ch (fn (c) (eq (compare c #\\a) (char->int c))))
(law neg (fn (n) (eq (big n) (compare n 3))))");
        let e = encode::encode(&attempt(&c, "ch").unwrap(), Options::default());
        assert!(e.decls.contains("(_ bv97 21)"), "{}", e.decls);
        assert!(e.decls.contains("((_ zero_extend 42) |x0|)"), "{}", e.decls);
        assert!(e.decls.contains("(bvult |x0| (_ bv97 21))"), "{}", e.decls);
        assert_eq!(
            e.inputs,
            [(
                "(_ BitVec 21)".to_string(),
                Some("|valid:Char|".to_string())
            )]
        );
        let e = encode::encode(&attempt(&c, "neg").unwrap(), Options::default());
        assert!(
            e.decls.contains("(_ bv9223372036854775807 63)"),
            "{}",
            e.decls
        );
    });
}

#[test]
fn only_value_sorts_are_declared() {
    alang_smt::on_stack(|| {
        let c = cb(CORPUS_LAWS);
        let p = attempt(&c, "vh").unwrap();
        let e = encode::encode(&p, Options::default());
        assert!(!e.decls.contains("((|T:Z| 0))"), "{}", e.decls);
        assert!(
            e.decls
                .contains("(declare-datatypes ((|T:Vec<S<Z>,Int>| 0))"),
            "{}",
            e.decls
        );
    });
}

#[test]
fn mutual_data_and_compare_helpers() {
    alang_smt::on_stack(|| {
        let c = cb(CORPUS_LAWS);
        let e = encode::encode(&attempt(&c, "tree-cmp").unwrap(), Options::default());
        let d = &e.decls;
        assert!(
            d.contains(
                "(declare-datatypes ((|T:Tree| 0) (|T:Forest| 0)) (((|T:Tree.Node| \
                 (|T:Tree.Node.0| (_ BitVec 63)) (|T:Tree.Node.1| |T:Forest|))) \
                 ((|T:Forest.FNil|) (|T:Forest.FCons| (|T:Forest.FCons.0| |T:Tree|) \
                 (|T:Forest.FCons.1| |T:Forest|)))))\n"
            ),
            "{d}"
        );
        assert!(
            d.contains("(define-fun |tag:T:Tree| ((|x| |T:Tree|)) (_ BitVec 63) (_ bv0 63))\n"),
            "{d}"
        );
        assert!(
            d.contains(
                "(define-fun |tag:T:Forest| ((|x| |T:Forest|)) (_ BitVec 63) \
                 (ite ((_ is |T:Forest.FNil|) |x|) (_ bv0 63) (_ bv1 63)))\n"
            ),
            "{d}"
        );
        assert!(
            d.contains(
                "(define-funs-rec ((|compare:T:Tree| ((|a| |T:Tree|) (|b| |T:Tree|)) \
                 (_ BitVec 63)) (|compare:T:Forest| ((|a| |T:Forest|) (|b| |T:Forest|)) \
                 (_ BitVec 63))) "
            ),
            "{d}"
        );
        // Compare on (List (Pair Int Char)) needs validity for its inputs.
        let e = encode::encode(&attempt(&c, "cmp-antisym").unwrap(), Options::default());
        assert_eq!(
            e.inputs[0],
            (
                "|T:List<Pair<Int,Char>>|".to_string(),
                Some("|valid:T:List<Pair<Int,Char>>|".to_string())
            )
        );
        assert!(e.decls.contains("|compare:T:Pair<Int,Char>|"));
    });
}

/// `e`'s declarations plus the property negated over declared, valid inputs.
fn negated(e: &encode::Encoded) -> String {
    let mut script = e.decls.clone();
    let mut args = Vec::new();
    for (i, (sort, valid)) in e.inputs.iter().enumerate() {
        let x = format!("|in{i}|");
        script.push_str(&format!("(declare-const {x} {sort})\n"));
        if let Some(v) = valid {
            script.push_str(&format!("(assert ({v} {x}))\n"));
        }
        args.push(x);
    }
    let call = if args.is_empty() {
        e.entry.clone()
    } else {
        format!("({} {})", e.entry, args.join(" "))
    };
    script.push_str(&format!("(assert (not {call}))\n"));
    script
}

fn ask(s: &mut Solver, script: String, timeout: Duration) -> Answer {
    s.query(
        &Query {
            script,
            values: vec![],
        },
        timeout,
    )
    .answer
}

fn internal(a: &Answer) -> bool {
    matches!(a, Answer::Unknown(m) if m.starts_with("internal:"))
}

/// How many times a query is asked before an `internal: …` answer fails a test. z3 5.4.1 hits
/// an assertion (theory_bv.cpp:1132, "UNEXPECTED CODE WAS REACHED") in about 1 of 50 runs of
/// tree-cmp's negated query when its own `:timeout` cancels the search under load, at any
/// budget; one retry was not enough under four concurrent test runs.
const ATTEMPTS: usize = 3;

/// `ask`, asked again on a fresh solver while the answer is `internal: …` (a z3 crash, or a
/// handshake missed under load), up to [`ATTEMPTS`] times. A decided answer is never retried,
/// so a wrong `sat` still fails; an `internal` answer every time is returned and fails the caller.
fn ask_robust(spec: &SolverSpec, s: &mut Solver, script: String, timeout: Duration) -> Answer {
    let mut a = ask(s, script.clone(), timeout);
    for _ in 1..ATTEMPTS {
        if !internal(&a) {
            break;
        }
        *s = Solver::start(spec).unwrap_or_else(|e| panic!("{e}"));
        a = ask(s, script.clone(), timeout);
    }
    a
}

#[test]
fn the_solver_accepts_every_encoded_program() {
    let Some(spec) = alang_smt::test_solver() else {
        return;
    };
    alang_smt::on_stack(move || {
        let mut s = Solver::start(&spec).unwrap();
        let c = cb(CORPUS_LAWS);
        let props = c.props().unwrap();
        assert!(props.len() >= 15, "{}", props.len());
        for p in props {
            let prog = attempt(&c, &p.name).unwrap_or_else(|n| panic!("{}: {}", p.name, n.0));
            let e = encode::encode(&prog, Options::default());
            let a = ask_robust(&spec, &mut s, e.decls.clone(), EASY);
            assert_eq!(a, Answer::Sat, "{}\n{}", p.name, e.decls);
            // Every corpus law holds, so a sat answer is a wrong encoding; unsat, unknown or a
            // timeout are all well-formed (a short timeout under load is not decided). Only an
            // `internal` answer that survives a retry on a fresh solver fails.
            let a = ask_robust(&spec, &mut s, negated(&e), Duration::from_millis(500));
            assert!(
                a != Answer::Sat && !internal(&a),
                "{}: {a:?}\n{}",
                p.name,
                e.decls
            );
        }
    });
}

#[test]
fn false_and_sabotaged_laws_are_satisfiable_when_negated() {
    let Some(spec) = alang_smt::test_solver() else {
        return;
    };
    alang_smt::on_stack(move || {
        let mut s = Solver::start(&spec).unwrap();
        let c = cb("(law empty (fn (xs) (eq (length xs) 0)))
(law small (fn (c) (< (char->int c) 1114111)))
(law comm (fn (a b) (eq (+ a b) (+ b a))))");
        for (law, sabotage) in [("empty", false), ("small", false), ("comm", true)] {
            let e = encode::encode(&attempt(&c, law).unwrap(), Options { sabotage });
            assert_eq!(
                ask_robust(&spec, &mut s, negated(&e), EASY),
                Answer::Sat,
                "{law}"
            );
        }
        // Validity keeps surrogates and out-of-range code points out.
        let e = encode::encode(&attempt(&c, "small").unwrap(), Options::default());
        let script = negated(&e).replace(
            "(assert (not (|prop| |in0|)))",
            "(assert (not (|prop| |in0|)))\n(assert (not (= |in0| (_ bv1114111 21))))",
        );
        assert_eq!(ask_robust(&spec, &mut s, script, EASY), Answer::Unsat);
    });
}

#[test]
fn a_cancelled_query_does_not_take_the_next_one_down() {
    let Some(spec) = alang_smt::test_solver() else {
        return;
    };
    alang_smt::on_stack(move || {
        let mut s = Solver::start(&spec).unwrap();
        let c = cb(CORPUS_LAWS);
        // Compare's recursive helpers in scope, and a query that surely times out: z3 5.4.1
        // used to crash on the next command after cancelling such a query.
        let e = encode::encode(&attempt(&c, "cmp-antisym").unwrap(), Options::default());
        let a = ask(
            &mut s,
            format!("{}{HARD}", negated(&e)),
            Duration::from_millis(300),
        );
        assert_eq!(a, Answer::Timeout);
        let a = ask(&mut s, "(declare-const y Bool)".into(), EASY);
        assert_eq!(a, Answer::Sat);
    });
}

/// The largest `n` for which `make(n)` defines (it is near the parser's nesting limit).
fn deepest(make: impl Fn(usize) -> String) -> (Codebase, usize) {
    let mut n = alang_syntax::MAX_DEPTH;
    loop {
        let mut c = Codebase::open_in_memory().unwrap();
        if c.define(&make(n)).is_ok() {
            return (c, n);
        }
        n = n.checked_sub(8).expect("some depth defines");
    }
}

#[test]
fn bodies_nested_to_the_parser_limit_encode() {
    let solver = alang_smt::test_solver();
    alang_smt::on_stack(move || {
        let lets = |n: usize| {
            let mut s = String::from("(law deep (fn (n) ");
            for i in 0..n {
                let prev = if i == 0 {
                    "n".to_string()
                } else {
                    format!("x{}", i - 1)
                };
                s.push_str(&format!("(let ((x{i} (+ {prev} 1))) "));
            }
            s.push_str("(eq n n)");
            s.push_str(&")".repeat(n + 2));
            s
        };
        let ifs = |n: usize| {
            let mut s = String::from("(law deep (fn (n) (eq ");
            for i in 0..n {
                s.push_str(&format!("(if (eq n {i}) {i} "));
            }
            s.push('n');
            s.push_str(&")".repeat(n));
            s.push_str(" n)))");
            s
        };
        let mut s = solver.map(|spec| Solver::start(&spec).unwrap());
        for make in [&lets as &dyn Fn(usize) -> String, &ifs] {
            let (c, n) = deepest(make);
            assert!(n >= 1000, "{n}");
            let p = attempt(&c, "deep").unwrap_or_else(|e| panic!("{e:?}"));
            let e = encode::encode(&p, Options::default());
            if let Some(s) = s.as_mut() {
                let r = s.query(
                    &Query {
                        script: e.decls.clone(),
                        values: vec![],
                    },
                    EASY,
                );
                assert!(
                    !matches!(r.answer, Answer::Unknown(ref m) if m.starts_with("internal:")),
                    "{:?}",
                    r.answer
                );
            }
        }
    });
}

#[test]
fn a_sat_query_that_unfolds_recursion_does_not_take_the_next_one_down() {
    let Some(spec) = alang_smt::test_solver() else {
        return;
    };
    alang_smt::on_stack(move || {
        let mut s = Solver::start(&spec).unwrap();
        let c = cb("(data Tree (Node Int Forest))
(data Forest (FNil) (FCons Tree Forest))
(def tsize (fn (t) (match t ((Node _ f) (+ 1 (fsize f))))))
(def fsize (fn (f) (match f ((FNil) 0) ((FCons t r) (+ (tsize t) (fsize r))))))
(law small (fn (t) (not (> (tsize t) 1))))");
        // False (a tree of two nodes): sat, found by unfolding tsize/fsize. z3 5.4.1 used to
        // crash on the next check-sat once this scope was popped.
        let e = encode::encode(&attempt(&c, "small").unwrap(), Options::default());
        assert_eq!(ask(&mut s, negated(&e), EASY), Answer::Sat);
        let a = ask(&mut s, "(declare-const y Bool) (assert y)".into(), EASY);
        assert_eq!(a, Answer::Sat);
        assert_eq!(s.starts(), 1, "the same process answered both");
    });
}
