//! The SMT-LIB2 encoding (A7–A10): deterministic text that the solver accepts.

use std::time::Duration;

use alang_smt::encode::{self, Options};
use alang_smt::mono::{self, NotAttempted};
use alang_smt::{Answer, Query, Solver};
use alang_store::{Codebase, Kind, MemberRef, PropInfo};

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
(law tree-typed (fn (t) (eq (tsize t) (tsize t))))
(def len (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (len r))))))
(def insert (fn (x xs) (match xs ((Nil) (Cons x (Nil))) ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (insert x r)))))))
(law ilen (fn (x xs) (eq (len (insert x xs)) (+ 1 (len xs)))))";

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
            let a = ask(&mut s, e.decls.clone(), EASY);
            assert_eq!(a, Answer::Sat, "{}\n{}", p.name, e.decls);
            // Every corpus law holds, so a sat answer is a wrong encoding; unsat, unknown or a
            // timeout are all well-formed. z3 5.4.1 sometimes crashes when its own timeout
            // cancels this search under load; the solver reports that crash as the timeout.
            let a = ask(&mut s, negated(&e), Duration::from_millis(500));
            assert!(
                a != Answer::Sat
                    && !matches!(a, Answer::Unknown(ref m) if m.starts_with("internal:")),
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
            assert_eq!(ask(&mut s, negated(&e), EASY), Answer::Sat, "{law}");
        }
        // Validity keeps surrogates and out-of-range code points out.
        let e = encode::encode(&attempt(&c, "small").unwrap(), Options::default());
        let script = negated(&e).replace(
            "(assert (not (|prop| |in0|)))",
            "(assert (not (|prop| |in0|)))\n(assert (not (= |in0| (_ bv1114111 21))))",
        );
        assert_eq!(ask(&mut s, script, EASY), Answer::Unsat);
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

/// A callee interface provider for tests (V6 A6): each listed callee's interface is the listed
/// props, every other callee is inlined; it records every callee mono asks about.
struct Fixed {
    props: Vec<(MemberRef, Vec<PropInfo>)>,
    asked: Vec<MemberRef>,
}

impl mono::Specs for Fixed {
    fn interface(&mut self, callee: MemberRef) -> Option<Vec<PropInfo>> {
        self.asked.push(callee);
        self.props
            .iter()
            .find(|(c, _)| *c == callee)
            .map(|(_, ps)| ps.clone())
    }

    fn requires(&mut self, _: MemberRef) -> Vec<(String, MemberRef)> {
        Vec::new()
    }
}

fn term(c: &Codebase, name: &str) -> MemberRef {
    c.current_member(Kind::Term, name).unwrap().unwrap()
}

fn prop(c: &Codebase, name: &str) -> PropInfo {
    c.props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == name)
        .unwrap()
}

/// `law` (or a spec property, against its implementation) with `specs` as the provider.
fn with_specs(c: &Codebase, law: &str, specs: &mut Fixed) -> Result<mono::Program, NotAttempted> {
    let p = prop(c, law);
    let imp = match c.implementation(&p).unwrap() {
        alang_store::Implementation::Term(m) => Some(m),
        _ => None,
    };
    mono::property_with(c, p.member, &p.name, imp, specs)
}

const LEN_SUM: &str = "(spec append : (forall (a) (-> (List a) (List a) (List a)))
  (prop len-sum (fn (xs ys) (eq (length (append xs ys)) (+ (length xs) (length ys))))))
(law twice (fn (xs) (eq (length (append xs xs)) (+ (length xs) (length xs)))))";

#[test]
fn an_abstracted_callee_is_declared_and_its_props_asserted() {
    let spec = alang_smt::test_solver();
    alang_smt::on_stack(move || {
        let c = cb(LEN_SUM);
        let append = term(&c, "append");
        let len_sum = prop(&c, "append/len-sum");
        let specs = || Fixed {
            props: vec![(append, vec![len_sum.clone()])],
            asked: Vec::new(),
        };
        let p = with_specs(&c, "twice", &mut specs()).unwrap();
        assert_eq!(p.abstracted, [("append".to_string(), append)]);
        assert_eq!(p.axioms.len(), 1);
        assert_eq!(p.axioms[0].prop, len_sum.member);
        assert_eq!(p.axioms[0].name, "append/len-sum");
        assert_eq!(p.axioms[0].params.len(), 2);
        let opaque: Vec<&str> = p
            .funs
            .iter()
            .filter(|f| f.opaque)
            .map(|f| f.display.as_str())
            .collect();
        assert_eq!(opaque, ["append<Int>"]);
        let e = encode::encode(&p, Options::default());
        let declared = "(declare-fun |f:append<Int>| (|T:List<Int>| |T:List<Int>|) |T:List<Int>|)";
        assert!(e.decls.contains(declared), "{}", e.decls);
        assert!(e.opaque_decls.contains(declared), "{}", e.opaque_decls);
        assert!(!e.decls.contains("|f:append<Int>| (("), "{}", e.decls);
        let axiom = "(assert (forall ((|a0_0| |T:List<Int>|) (|a0_1| |T:List<Int>|)) ";
        assert!(e.decls.contains(axiom), "{}", e.decls);
        assert!(e.opaque_decls.contains(axiom), "{}", e.opaque_decls);
        // Triggered by the callee's application: z3's own choice adds the multi-pattern
        // `{length a, length b}`, which loops on every `length` term.
        assert!(
            e.decls
                .contains(":pattern ((|f:append<Int>| |a0_0| |a0_1|))"),
            "{}",
            e.decls
        );
        // After the functions, before the entry.
        let at = |s: &str| e.decls.find(s).unwrap();
        assert!(at(declared) < at("(define-fun-rec |f:length<Int>|"));
        assert!(at("(define-fun-rec |f:length<Int>|") < at(axiom));
        assert!(at(axiom) < at("(define-fun |prop|"));
        // Byte-identical across encodes and across programs.
        assert_eq!(e.decls, encode::encode(&p, Options::default()).decls);
        let q = with_specs(&c, "twice", &mut specs()).unwrap();
        assert_eq!(e.decls, encode::encode(&q, Options::default()).decls);
        let Some(spec) = spec else { return };
        let mut s = Solver::start(&spec).unwrap();
        // Well-formed: an answer, never an error. (A model of a quantified axiom over an
        // uninterpreted function and a recursive one is often beyond z3: sat or a timeout.)
        let a = ask(&mut s, e.decls.clone(), Duration::from_secs(2));
        assert!(
            matches!(a, Answer::Sat | Answer::Timeout),
            "{a:?}\n{}",
            e.decls
        );
        // The axiom alone proves it: append's body is not in the program.
        assert_eq!(ask(&mut s, negated(&e), EASY), Answer::Unsat);
    });
}

#[test]
fn without_an_interface_nothing_is_abstracted() {
    alang_smt::on_stack(|| {
        let c = cb(LEN_SUM);
        let mut none = Fixed {
            props: Vec::new(),
            asked: Vec::new(),
        };
        let p = with_specs(&c, "twice", &mut none).unwrap();
        assert!(p.abstracted.is_empty() && p.axioms.is_empty());
        assert!(p.funs.iter().all(|f| !f.opaque));
        assert_eq!(
            encode::encode(&p, Options::default()).decls,
            encode::encode(&attempt(&c, "twice").unwrap(), Options::default()).decls
        );
        assert!(none.asked.contains(&term(&c, "append")), "{:?}", none.asked);
    });
}

#[test]
fn only_eligible_callees_are_asked_about() {
    alang_smt::on_stack(|| {
        let c = cb("(data Nat (Z) (S Nat))
(def ev? (fn (n) (match n ((Z) true) ((S m) (od? m)))))
(def od? (fn (n) (match n ((Z) false) ((S m) (ev? m)))))
(def dbl (fn (n) (+ n n)))
(spec dbl : (-> Int Int) (requires pos (fn (n) (> n 0))) (prop grow (fn (n) (> (dbl n) (- n 1)))))
(law mix (fn (n) (if (ev? (Z)) (eq (length (Cons true (Nil))) (length (Cons n (Nil)))) false)))");
        let mut rec = Fixed {
            props: Vec::new(),
            asked: Vec::new(),
        };
        // The subject and the requires row (the guard's call) are never asked about.
        with_specs(&c, "dbl/grow", &mut rec).unwrap();
        assert!(rec.asked.is_empty(), "{:?}", rec.asked);
        // A group of two, and a non-Int instance, are not; `length` at Int is.
        let mut rec = Fixed {
            props: Vec::new(),
            asked: Vec::new(),
        };
        with_specs(&c, "mix", &mut rec).unwrap();
        assert_eq!(rec.asked, [term(&c, "length")]);
    });
}

#[test]
fn a_requires_row_is_never_abstracted_even_if_offered() {
    alang_smt::on_stack(|| {
        let c = cb("(def dbl (fn (n) (+ n n)))
(spec dbl : (-> Int Int) (requires pos (fn (n) (> n 0)))
  (prop grow (fn (n) (> (dbl n) n))))
(law uses (fn (n) (> (dbl n) n)))");
        let pos = c.requires("dbl").unwrap().remove(0);
        let grow = prop(&c, "dbl/grow");
        // `dbl` is abstracted in `uses`, so its axiom (guarded by `pos`) calls the requires row,
        // which stays inlined although the provider offers it an interface.
        let dbl = term(&c, "dbl");
        let mut offered = Fixed {
            props: vec![(pos.member, vec![grow.clone()]), (dbl, vec![grow.clone()])],
            asked: Vec::new(),
        };
        let p = with_specs(&c, "uses", &mut offered).unwrap();
        assert_eq!(p.abstracted, [("dbl".to_string(), dbl)]);
        assert!(p.funs.iter().any(|f| f.member == pos.member && !f.opaque));
        assert!(!offered.asked.contains(&pos.member));
    });
}

#[test]
fn an_axioms_divisions_have_no_obligations() {
    alang_smt::on_stack(|| {
        let c = cb("(def half (fn (n) (/ n 2)))
(spec half : (-> Int Int) (prop scaled (fn (n d) (eq (* 0 (/ (half n) d)) 0))))
(law uses (fn (n) (<= (half n) (half n))))");
        let half = term(&c, "half");
        let mut specs = Fixed {
            props: vec![(half, vec![prop(&c, "half/scaled")])],
            asked: Vec::new(),
        };
        let p = with_specs(&c, "uses", &mut specs).unwrap();
        assert_eq!(p.abstracted, [("half".to_string(), half)]);
        // The axiom's `/` is a site, marked as an axiom's; `half`'s own is never walked.
        assert_eq!(p.sites.len(), 1, "{:?}", p.sites);
        assert!(p.sites[0].in_axiom);
        let e = encode::encode(&p, Options::default());
        assert!(alang_smt::query::definedness(&p, &e).is_empty());
    });
}

#[test]
fn a_callee_reached_from_an_axiom_brings_its_own_axioms() {
    alang_smt::on_stack(|| {
        let c = cb("(def h (fn (n) (+ n 1)))
(def g (fn (n) (h n)))
(spec g : (-> Int Int) (prop via-h (fn (n) (eq (g n) (h n)))))
(spec h : (-> Int Int) (prop succ (fn (n) (eq (h n) (+ n 1)))))
(law uses (fn (n) (eq (g n) (+ n 1))))");
        let (g, h) = (term(&c, "g"), term(&c, "h"));
        let mut specs = Fixed {
            props: vec![
                (g, vec![prop(&c, "g/via-h")]),
                (h, vec![prop(&c, "h/succ")]),
            ],
            asked: Vec::new(),
        };
        let p = with_specs(&c, "uses", &mut specs).unwrap();
        assert_eq!(p.abstracted, [("g".to_string(), g), ("h".to_string(), h)]);
        let names: Vec<&str> = p.axioms.iter().map(|a| a.name.as_str()).collect();
        assert_eq!(names, ["g/via-h", "h/succ"]);
        // Each callee is asked about once.
        assert_eq!(specs.asked, [g, h]);
    });
}

#[test]
fn a_trigger_calls_only_functions_that_stay_applications() {
    alang_smt::on_stack(|| {
        let c = cb("(def inc (fn (n) (+ n 1)))
(def g (fn (n) n))
(spec g : (-> Int Int) (prop via-inc (fn (n) (eq (g (inc n)) (inc n))))
  (prop via-length (fn (xs) (eq (g (length xs)) (length xs)))))
(law uses (fn (n) (eq (g n) n)))");
        let g = term(&c, "g");
        let mut specs = Fixed {
            props: vec![(g, vec![prop(&c, "g/via-inc"), prop(&c, "g/via-length")])],
            asked: Vec::new(),
        };
        let p = with_specs(&c, "uses", &mut specs).unwrap();
        let names: Vec<&str> = p.axioms.iter().map(|a| a.name.as_str()).collect();
        assert_eq!(names, ["g/via-inc", "g/via-length"]);
        let e = encode::encode(&p, Options::default());
        let axioms: Vec<&str> = e
            .decls
            .lines()
            .filter(|l| l.starts_with("(assert (forall"))
            .collect();
        assert_eq!(axioms.len(), 2, "{}", e.decls);
        // `inc` is a define-fun, which z3 expands: `(g (inc a))` is no trigger.
        assert!(!axioms[0].contains(":pattern"), "{}", axioms[0]);
        // `length` is recursive, so it stays an application.
        assert!(
            axioms[1].contains(":pattern ((|f:g<Int>| (|f:length<Int>| |a1_0|)))"),
            "{}",
            axioms[1]
        );
    });
}
