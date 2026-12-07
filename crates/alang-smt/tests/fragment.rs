//! The fragment check (A1–A6): which properties are attempted, and the reasons for the rest.
//! No solver is needed.

use alang_smt::SiteKind;
use alang_smt::mono::{self, MExpr, MTy, NotAttempted};
use alang_store::{Codebase, HDef};

/// A closed expression, checked and converted as `eval` does.
fn closed_def(c: &Codebase, src: &str) -> HDef {
    let cx = c.eval_context().unwrap();
    let e = alang_syntax::parse_expr(src).unwrap();
    let d = cx.check_expr(&e).unwrap_or_else(|d| panic!("{d:?}"));
    cx.convert(&d).unwrap()
}

const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))
(def map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons (f x) (map f r))))))
(def spin (fn (n) (if (eq n 0) 0 (spin (- n 1)))))
(def halve (fn (n) (/ n 2)))
(def panic-ish (fn (n) (if (eq n 0) (panic \"zero\") n)))
(def name-len (fn (s) (string-length s)))";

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

#[test]
fn first_order_list_laws_are_attempted() {
    let c = cb("(law len-append (fn (a b) (eq (length (append a b)) (+ (length a) (length b)))))");
    let p = attempt(&c, "len-append").unwrap();
    assert_eq!(p.params.len(), 2);
    assert!(p.assumed.is_empty());
    assert!(p.datas.iter().any(|d| d.display == "List<Int>"));
    assert_eq!(p.ret, MTy::Bool);
    let names: Vec<&str> = p.funs.iter().map(|f| f.display.as_str()).collect();
    assert_eq!(names, ["append<Int>", "length<Int>"]);
}

#[test]
fn reasons_name_the_first_offender() {
    let c = cb("(law l1 (fn (xs) (eq (map (fn (x) x) xs) xs)))
(law l2 (fn (n) (eq (spin n) 0)))
(law l3 (fn (n) (eq (panic-ish n) 0)))
(law l4 (fn (s) (eq (name-len s) (name-len s))))
(law l5 (fn (n) (eq (show n) (show n))))");
    let why = |l| attempt(&c, l).unwrap_err().0;
    // V5.1 P-1: a lambda argument is lifted.
    assert!(attempt(&c, "l1").is_ok());
    assert_eq!(why("l2"), "may not terminate: spin");
    assert_eq!(why("l3"), "uses `panic` in panic-ish");
    assert_eq!(why("l4"), "uses String in l4");
    assert_eq!(why("l5"), "uses `show` in l5");
}

#[test]
fn other_syntax_reasons() {
    let c = cb("(def twice (fn (f x) (f (f x))))
(def add (fn (a b) (+ a b)))
(law p1 (fn (n) (eq (twice (fn (x) x) n) n)))
(law p2 (fn (n) (let ((g (add 1))) (eq (g n) (+ n 1)))))
(law p3 (fn (n) (eq (let ((id (fn (x) x))) (id n)) n)))
(law p4 (fn (n) (eq (int->char n) (int->char n))))
(law p5 (fn (x) (eq x 1.5)))
(law p6 (fn (n) (eq (add n 1) (+ 1 n))))
(law p7 (fn (n) (let ((b #x\"00\")) (eq n n))))
(law p8 (fn (b) (eq b #x\"00\")))");
    let why = |l| attempt(&c, l).unwrap_err().0;
    assert!(attempt(&c, "p1").is_ok());
    assert_eq!(why("p2"), "uses a function value in p2");
    assert_eq!(why("p3"), "uses a polymorphic let in p3");
    // V5.1 item 1: `int->char` is in the fragment, each use an obligation site.
    let p = attempt(&c, "p4").unwrap_or_else(|n| panic!("{n:?}"));
    assert_eq!(p.sites.len(), 2, "{:?}", p.sites);
    assert!(p.sites.iter().all(|s| s.kind == SiteKind::IntToChar));
    assert_eq!(why("p5"), "uses Float in p5");
    // p7 reaches the Bytes literal; p8's Bytes parameter is refused by its type first.
    assert_eq!(why("p7"), "uses Bytes in p7");
    assert_eq!(why("p8"), "uses Bytes in p8");
    assert!(attempt(&c, "p6").is_ok());
}

#[test]
fn effects_other_than_exn_are_refused() {
    let c = cb("(def say (fn (n) (let ((u (print \"x\"))) n)))
(def bump (fn (n) (ref-get (ref n))))");
    // Laws may not do io, so the effect reasons are checked through a definition the law can't
    // reach directly: build the program for the closed expression instead.
    let check = |src: &str| mono::closed(&c, &closed_def(&c, src)).map(|_| ());
    assert_eq!(
        check("(say 1)").unwrap_err().0,
        "does io in say",
        "an io callee is refused"
    );
    assert_eq!(check("(bump 1)").unwrap_err().0, "uses st in bump");
}

#[test]
fn division_is_admitted_and_its_sites_are_recorded_with_paths() {
    let c = cb("(law halves (fn (n) (eq (halve n) (/ n 2))))");
    let p = attempt(&c, "halves").unwrap();
    // The property body's site, then `halve`'s.
    let funs: Vec<bool> = p.sites.iter().map(|s| s.fun.is_some()).collect();
    assert_eq!(funs, [false, true]);
    let paths: Vec<&str> = p.sites.iter().map(|s| s.path.as_str()).collect();
    assert_eq!(
        paths,
        [
            "halves/body/fn-body/arg[1]: (/ n 2)",
            "halve/body/fn-body: (/ n 2)"
        ]
    );
}

#[test]
fn an_assumption_is_allowed_and_recorded() {
    let c = cb("(assume-total spin)\n(law l2 (fn (n) (eq (spin n) 0)))");
    let p = attempt(&c, "l2").unwrap();
    assert_eq!(
        p.assumed
            .iter()
            .map(|(n, _)| n.as_str())
            .collect::<Vec<_>>(),
        ["spin"]
    );
}

#[test]
fn spec_properties_substitute_the_subject() {
    let c = cb("(def rev (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (append (rev r) (Cons x (Nil)))))))
(spec rev : (forall (a) (-> (List a) (List a))) (prop keeps-length (fn (xs) (eq (length (rev xs)) (length xs)))))");
    let p = attempt(&c, "rev/keeps-length").unwrap();
    assert_eq!(p.params.len(), 1); // the subject is not an input
    assert!(
        p.funs.iter().any(|f| f.display == "rev<Int>"),
        "{:?}",
        p.funs
    );
    // The property's only binder is its input.
    fn max_var(e: &MExpr) -> Option<u32> {
        match e {
            MExpr::Var(i) => Some(*i),
            MExpr::Call(_, a) | MExpr::Prim(_, a) | MExpr::Ctor(_, _, a) => {
                a.iter().filter_map(max_var).max()
            }
            MExpr::Eq(_, a, b) | MExpr::Compare(_, a, b) | MExpr::Div(_, _, a, b) => {
                max_var(a).max(max_var(b))
            }
            _ => None,
        }
    }
    assert_eq!(max_var(&p.body), Some(0));
}

#[test]
fn gadt_instances_drop_impossible_constructors() {
    let c = cb("(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool)))
  (Add : (-> (Expr Int) (Expr Int) (Expr Int))) (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))))
(def ev : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) b) ((Add x y) (+ (ev x) (ev y))) ((If c a b) (if (ev c) (ev a) (ev b))))))
(law ev-int (fn (e) (eq (ev (Add e (Lit 0))) (+ (ev e) 0))))");
    let p = attempt(&c, "ev-int").unwrap(); // type variables of the law are Int
    let int_expr = p.datas.iter().find(|d| d.display == "Expr<Int>").unwrap();
    let names: Vec<&str> = int_expr.ctors.iter().map(|k| k.name.as_str()).collect();
    assert_eq!(names, ["Lit", "Add", "If"]);
    assert_eq!(
        int_expr.ctors.iter().map(|k| k.index).collect::<Vec<_>>(),
        [0, 2, 3]
    );
    let bool_expr = p.datas.iter().find(|d| d.display == "Expr<Bool>").unwrap();
    let names: Vec<&str> = bool_expr.ctors.iter().map(|k| k.name.as_str()).collect();
    assert_eq!(names, ["BoolE", "If"]);
}

#[test]
fn data_reasons() {
    // Properties can't take these types as inputs (they can't be generated), so closed
    // expressions reach them.
    let c = cb("(data Never (Never Never))
(data Void)
(data (Maybe a) (No) (Yes a))
(def no-never : (-> Int (Maybe Never)) (fn (n) (No)))
(def no-void : (-> Int (Maybe Void)) (fn (n) (No)))");
    let why = |src: &str| mono::closed(&c, &closed_def(&c, src)).unwrap_err().0;
    assert_eq!(
        why("(no-never 1)"),
        "uses Never, which has no finite values, in no-never"
    );
    assert_eq!(why("(no-void 1)"), "uses the empty type Void in no-void");
}

#[test]
fn programs_are_deterministic() {
    let c = cb("(law len-append (fn (a b) (eq (length (append a b)) (+ (length a) (length b)))))
(law halves (fn (n) (eq (halve n) (/ n 2))))
(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool)))
  (Add : (-> (Expr Int) (Expr Int) (Expr Int))) (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))))
(def ev : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) b) ((Add x y) (+ (ev x) (ev y))) ((If c a b) (if (ev c) (ev a) (ev b))))))
(law ev-int (fn (e) (eq (ev e) (ev e))))");
    for law in ["len-append", "halves", "ev-int"] {
        let a = format!("{:?}", attempt(&c, law).unwrap());
        let b = format!("{:?}", attempt(&c, law).unwrap());
        assert_eq!(a, b, "{law}");
    }
}

#[test]
fn closed_expressions_build_programs() {
    let c = cb("");
    let def = closed_def(&c, "(length (append (Cons 1 (Nil)) (Cons 2 (Nil))))");
    let p = mono::closed(&c, &def).unwrap();
    assert!(p.params.is_empty());
    assert_eq!(p.ret, MTy::Int);
    let def = closed_def(&c, "(% 7 2)");
    let p = mono::closed(&c, &def).unwrap();
    assert_eq!(p.sites.len(), 1);
}

#[test]
fn more_shapes() {
    let c = cb("(data Ex (Ex : (forall (a) (-> a Ex))))
(data (Nest a) (Flat a) (Deep (Nest (List a))))
(def ev-len (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (od-len r))))))
(def od-len (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (ev-len r))))))
(def k 5)
;; Polymorphic recursion: depth<Int> calls depth<List<Int>>, … without end.
(def depth : (forall (a) (-> (Nest a) Int)) (fn (n) (match n ((Flat _) 0) ((Deep m) (+ 1 (depth m))))))
(def wrap (fn (n) (Ex n)))
(def calls-spin (fn (n) (+ (spin n) k)))
(law m1 (fn (xs) (eq (ev-len xs) (+ k (od-len xs)))))
(law m2 (fn (n) (eq (depth n) 0)))
(law m3 (fn (n) (eq (calls-spin n) 0)))
(law m4 (fn (n) (eq (char->int #\\a) (compare n n))))");
    let p = attempt(&c, "m1").unwrap();
    let names: Vec<&str> = p.funs.iter().map(|f| f.display.as_str()).collect();
    assert_eq!(names, ["ev-len<Int>", "k", "od-len<Int>"]);
    assert_eq!(attempt(&c, "m2").unwrap_err().0, "needs too many instances");
    assert_eq!(attempt(&c, "m3").unwrap_err().0, "may not terminate: spin");
    assert!(attempt(&c, "m4").is_ok());
    let why = mono::closed(&c, &closed_def(&c, "(wrap 1)")).unwrap_err().0;
    assert_eq!(why, "uses an existential constructor Ex in wrap");
}

#[test]
fn a_letrec_helper_is_lifted_per_instance() {
    let c = cb(
        "(def len2 (fn (xs) (letrec ((go (fn (ys) (match ys ((Nil) 0) ((Cons _ r) (+ 1 (go r))))))) (go xs))))
(law len2-nonneg (fn (xs) (>= (len2 xs) 0)))",
    );
    let p = attempt(&c, "len2-nonneg").unwrap_or_else(|e| panic!("{e:?}"));
    let names: Vec<&str> = p.funs.iter().map(|f| f.display.as_str()).collect();
    assert_eq!(names, ["len2<Int>", "len2<Int>/0<Int>"]);
    let go = &p.funs[1];
    assert_eq!(go.member, p.funs[0].member);
    assert!(go.lifted.is_some_and(|(_, j)| j == 0));
    assert_eq!(go.ret, MTy::Int);
}

#[test]
fn a_letrec_capturing_an_outer_variable_passes_it() {
    let c = cb(
        "(def addk (fn (k xs) (letrec ((go (fn (ys) (match ys ((Nil) k) ((Cons y r) (+ y (go r))))))) (go xs))))
(law addk-nil (fn (k) (eq (addk k (Nil)) k)))",
    );
    let p = attempt(&c, "addk-nil").unwrap_or_else(|e| panic!("{e:?}"));
    let go = p.funs.iter().find(|f| f.lifted.is_some()).unwrap();
    // The captured `k` first, then the member's own parameter.
    assert_eq!(go.params.len(), 2);
    assert_eq!(go.params[0], MTy::Int);
}

#[test]
fn a_letrec_member_used_as_a_value_is_not_attempted() {
    let c = cb(
        "(def esc (fn (n) (letrec ((f (fn (x) (+ x 1)))) (let ((g f)) (g n)))))
(law esc-id (fn (n) (eq (esc n) (+ n 1))))",
    );
    let why = attempt(&c, "esc-id").unwrap_err().0;
    assert!(why.contains("function value"), "{why}");
}

#[test]
fn a_letrec_group_shares_its_type_parameters() {
    // `ev` and `od` generalise one element type together. `f`'s value mentions `g`'s element
    // type, which `f`'s own type lacks: the body's call of `f` leaves it to the group, at Unit.
    let c = cb(
        "(def evod (fn (xs) (letrec ((ev (fn (ys) (match ys ((Nil) true) ((Cons _ r) (od r)))))
                          (od (fn (ys) (match ys ((Nil) false) ((Cons _ r) (ev r))))))
                   (ev xs))))
(def fg (fn (k) (letrec ((f (fn (n) (g n (Nil))))
                       (g (fn (n ys) (match ys ((Nil) n) ((Cons _ r) (g n r))))))
                 (f k))))
(law evod-self (fn (xs) (eq (evod xs) (evod xs))))
(law fg-id (fn (k) (eq (fg k) k)))",
    );
    let p = attempt(&c, "evod-self").unwrap_or_else(|e| panic!("{e:?}"));
    let names: Vec<&str> = p.funs.iter().map(|f| f.display.as_str()).collect();
    assert_eq!(names, ["evod<Int>", "evod<Int>/0<Int>", "evod<Int>/1<Int>"]);
    let p = attempt(&c, "fg-id").unwrap_or_else(|e| panic!("{e:?}"));
    let names: Vec<&str> = p.funs.iter().map(|f| f.display.as_str()).collect();
    assert_eq!(names, ["fg<Int>", "fg<Int>/0<Int>", "fg<Int>/1<Int,Unit>"]);
}

#[test]
fn a_polymorphic_letrec_member_is_lifted_at_each_type() {
    let c = cb("(def two (fn (xs ys) (letrec ((go (fn (zs) (match zs ((Nil) 0) ((Cons _ r) (+ 1 (go r))))))) (+ (go xs) (go ys)))))
(law two-nonneg (fn (xs) (>= (two xs (Cons true (Nil))) 0)))");
    let p = attempt(&c, "two-nonneg").unwrap_or_else(|e| panic!("{e:?}"));
    let names: Vec<&str> = p.funs.iter().map(|f| f.display.as_str()).collect();
    assert_eq!(
        names,
        [
            "two<Int,Bool>",
            "two<Int,Bool>/0<Int>",
            "two<Int,Bool>/0<Bool>"
        ]
    );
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
fn bodies_nested_to_the_parser_limit_fit_the_stack() {
    alang_smt::on_stack(|| {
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
            // One division site, at the innermost leaf.
            s.push_str("(/ n 1)");
            s.push_str(&")".repeat(n));
            s.push_str(" n)))");
            s
        };
        let plus = |n: usize| {
            let mut s = String::from("(law deep (fn (n) (eq ");
            s.push_str(&"(+ 1 ".repeat(n));
            s.push('n');
            s.push_str(&")".repeat(n));
            s.push_str(" n)))");
            s
        };
        let mut depths = Vec::new();
        let mut sites = Vec::new();
        for make in [&lets as &dyn Fn(usize) -> String, &ifs, &plus] {
            let (c, n) = deepest(make);
            depths.push(n);
            let p = attempt(&c, "deep").unwrap_or_else(|e| panic!("{e:?}"));
            sites.extend(p.sites);
        }
        // The deep site's path is abbreviated: the name, 3 segments, …, 3 segments, the text.
        assert_eq!(sites.len(), 1);
        assert_eq!(
            sites[0].path,
            "deep/body/fn-body/arg[0]/…/else/else/else: (/ n 1)"
        );
        // Each is within a few levels of the parser's limit.
        assert!(depths.iter().all(|d| *d >= 1000), "{depths:?}");
    });
}

#[test]
fn empty_types_may_be_gadt_indices() {
    let c = cb("(data Z)
(data (S n))
(data (Vec n a) (VNil : (forall (a) (Vec Z a))) (VCons : (forall (n a) (-> a (Vec n a) (Vec (S n) a)))))
(def vhead : (forall (n a) (-> (Vec (S n) a) a)) (fn (v) (match v ((VCons x _) x))))
(law vh (fn (x) (eq (vhead (VCons x (VNil))) x)))");
    let p = attempt(&c, "vh").unwrap();
    let z = p.datas.iter().find(|d| d.display == "Z").unwrap();
    assert!(z.ctors.is_empty(), "Z is only an index");
    assert!(!z.sort, "Z is never a value sort");
    let v = p
        .datas
        .iter()
        .find(|d| d.display == "Vec<S<Z>,Int>")
        .unwrap();
    assert_eq!(
        v.ctors.iter().map(|k| k.name.as_str()).collect::<Vec<_>>(),
        ["VCons"]
    );
    // As a value sort, an empty type is still refused.
    let c = cb(
        "(data Z)\n(data (Maybe a) (No) (Yes a))\n(def no-z : (-> Int (Maybe Z)) (fn (n) (No)))",
    );
    let why = mono::closed(&c, &closed_def(&c, "(no-z 1)")).unwrap_err().0;
    assert_eq!(why, "uses the empty type Z in no-z");
}

#[test]
fn assumptions_through_wrappers_groups_and_updates() {
    let c = cb("(assume-total spin)
(def wrap-spin (fn (n) (+ (spin n) 1)))
(law w (fn (n) (eq (wrap-spin n) 1)))");
    let p = attempt(&c, "w").unwrap();
    assert_eq!(
        p.assumed
            .iter()
            .map(|(n, _)| n.as_str())
            .collect::<Vec<_>>(),
        ["spin"]
    );

    // A mutual group with only one member assumed.
    let c = cb("(def ev2 (fn (a) (if (eq a 0) true (od2 (- a 1)))))
(def od2 (fn (a) (if (eq a 0) false (ev2 (- a 1)))))
(assume-total ev2)
(law g (fn (n) (ev2 n)))");
    assert_eq!(attempt(&c, "g").unwrap_err().0, "may not terminate: od2");

    // An assumed member calling an unassumed divergent one.
    let c = cb("(def outer (fn (n) (if (eq n 0) (spin n) (outer (- n 1)))))
(assume-total outer)
(law o (fn (n) (eq (outer n) 0)))");
    assert_eq!(attempt(&c, "o").unwrap_err().0, "may not terminate: spin");

    // A stale assumption: the assumed definition changed since.
    let mut c = cb("(assume-total spin)\n(law l2 (fn (n) (eq (spin n) 0)))");
    assert!(attempt(&c, "l2").is_ok());
    c.update("spin", "(def spin (fn (n) (if (eq n 1) 1 (spin (- n 1)))))")
        .unwrap_or_else(|d| panic!("{d:?}"));
    assert!(c.assumptions().unwrap().iter().all(|a| a.stale));
    assert_eq!(attempt(&c, "l2").unwrap_err().0, "may not terminate: spin");
}

#[test]
fn binders_are_numbered_innermost_first() {
    let c = cb("(data (Two a b) (Two a b))
(law pm (fn (a b) (eq (match (Two b a) ((Two x y) (- (- y x) a))) 0)))
(law pl (fn (a b) (let ((p (+ a 1)) (q (- p b))) (eq q a))))");
    let p = attempt(&c, "pm").unwrap();
    let body = format!("{:?}", p.body);
    assert!(
        body.contains("Ctor(0, 0, [Var(0), Var(1)])"),
        "the scrutinee (Two b a): {body}"
    );
    assert!(
        body.contains(
            "[(Ctor(0, 0, [Bind, Bind]), Prim(Sub, [Prim(Sub, [Var(0), Var(1)]), Var(3)]))]"
        ),
        "the arm (- (- y x) a): {body}"
    );
    let p = attempt(&c, "pl").unwrap();
    assert_eq!(
        format!("{:?}", p.body),
        "Let(Int, Prim(Add, [Var(1), Int(1)]), Let(Int, Prim(Sub, [Var(0), Var(1)]), Eq(Int, Var(0), Var(3))))"
    );
}

#[test]
fn function_values_and_quotes_are_refused() {
    let c = cb("(def fid (fn (x) x))
(def fcaf fid)
(def qq (fn (n) (eq (quote 1) (quote 1))))
(law lq (fn (n) (eq (fcaf n) n)))
(law lam (fn (n) (eq ((fn (x) x) n) n)))
(law fv (fn (n) (let ((g halve)) (eq (g n) (g n)))))
(law qlaw (fn (n) (qq n)))
(law boxed (fn (n) (match (Some (fn (x) x)) ((Some f) (eq (f n) n)) (_ true))))");
    let why = |l| attempt(&c, l).unwrap_err().0;
    assert_eq!(why("lq"), "uses a function value in lq");
    // A lambda stored in data is not a known function (V5.1 P-1, D2).
    assert_eq!(why("boxed"), "uses a function value in boxed");
    assert_eq!(why("lam"), "uses a function value in lam");
    // A function value used as a value (not called, not passed) stays refused (V5.1 P-1, D2);
    // `halve`, not `fid`, which would make a polymorphic let.
    assert_eq!(why("fv"), "uses a function value in fv");
    assert_eq!(why("qlaw"), "uses quote/splice in qq");
}

#[test]
fn division_sites_in_spec_properties_have_paths() {
    let c = cb("(spec halve : (-> Int Int) (prop halving (fn (n) (eq (halve n) (/ n 2)))))");
    let p = attempt(&c, "halve/halving").unwrap();
    let paths: Vec<&str> = p.sites.iter().map(|s| s.path.as_str()).collect();
    assert_eq!(paths.len(), 2, "{paths:?}");
    assert!(
        paths[0].starts_with("halve/halving/") && paths[0].ends_with(": (/ n 2)"),
        "{paths:?}"
    );
    assert_eq!(paths[1], "halve/body/fn-body: (/ n 2)");
}

#[test]
fn dead_gadt_arms_are_dropped() {
    let c = cb("(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool)))
  (Add : (-> (Expr Int) (Expr Int) (Expr Int))) (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))))
(def ev : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) b) ((Add x y) (+ (ev x) (ev y))) ((If c a b) (if (ev c) (ev a) (ev b))))))
(law ev-int (fn (e) (eq (ev e) (ev e))))");
    let p = attempt(&c, "ev-int").unwrap();
    let arms = |display: &str| {
        let f = p.funs.iter().find(|f| f.display == display).unwrap();
        let MExpr::Match(_, _, arms) = &f.body else {
            panic!("{:?}", f.body)
        };
        arms.iter()
            .map(|(pat, _)| match pat {
                mono::MPat::Ctor(_, k, _) => *k,
                other => panic!("{other:?}"),
            })
            .collect::<Vec<_>>()
    };
    // Positions in each instance's own constructor list: Expr<Int> is [Lit, Add, If],
    // Expr<Bool> is [BoolE, If].
    assert_eq!(arms("ev<Int>"), [0, 1, 2]);
    assert_eq!(arms("ev<Bool>"), [0, 1]);
}

const ASK: &str = "(effect Ask (ask : (-> Int)))
(def asks (fn (n) (+ n (ask))))
(def run-ask (fn (n) (handle (asks n) (ask (k) (k 0)))))
(data (Handler e) (H (-> Int (! e Int))))
(def pure-h (fn () (H (fn (x) x))))";

#[test]
fn a_law_with_a_handler_is_not_attempted() {
    let c = cb(&format!(
        "{ASK}\n(law h1 (fn (n) (eq (handle (+ n (ask)) (ask (k) (k 0))) n)))"
    ));
    assert_eq!(attempt(&c, "h1").unwrap_err().0, "uses a handler in h1");
}

#[test]
fn a_callee_that_handles_its_effect_inside_is_not_attempted() {
    // `asks` has `Ask` in its row; `run-ask` handles it, so the law itself is pure.
    let c = cb(&format!("{ASK}\n(law h2 (fn (n) (eq (run-ask n) n)))"));
    assert_eq!(
        attempt(&c, "h2").unwrap_err().0,
        "uses a handler in run-ask"
    );
}

#[test]
fn a_user_effect_is_named() {
    let c = cb(ASK);
    // A law can't perform `ask` unhandled (`type.unhandled_effect`), and neither can a closed
    // expression, so run the check on the member a law would reach: `asks` itself.
    let asks = c
        .current_member(alang_store::Kind::Term, "asks")
        .unwrap()
        .unwrap();
    assert_eq!(
        mono::property(&c, asks, "asks", None).unwrap_err().0,
        "uses effect Ask in asks"
    );
}

#[test]
fn a_type_with_a_row_parameter_is_not_attempted() {
    let c = cb(&format!(
        "{ASK}\n(law h3 (fn (n) (match (pure-h) ((H f) true))))"
    ));
    assert_eq!(
        attempt(&c, "h3").unwrap_err().0,
        "uses a type with effect parameters (Handler) in pure-h"
    );
}

/// A provider with each callee's current requires rows (V6 A12), and no interface.
struct Rows<'a>(&'a Codebase);

impl mono::Specs for Rows<'_> {
    fn interface(&mut self, _: alang_store::MemberRef) -> Option<Vec<alang_store::PropInfo>> {
        None
    }

    fn requires(
        &mut self,
        callee: alang_store::MemberRef,
    ) -> Vec<(String, alang_store::MemberRef)> {
        let name = self.0.term_name(&callee.hash, callee.idx).unwrap();
        self.0
            .requires(&name)
            .unwrap()
            .into_iter()
            .map(|r| (r.name.rsplit('/').next().unwrap().to_string(), r.member))
            .collect()
    }
}

#[test]
fn a_definition_has_a_call_site_per_call_in_its_own_body() {
    // `two` calls `pred` itself once, and through `mid`, whose call is not `two`'s site.
    let c = cb("(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))) (requires small (fn (n) (< n 100))))
(def mid (fn (n) (pred n)))
(def two (fn (n) (+ (pred n) (mid n))))");
    let two = c
        .current_member(alang_store::Kind::Term, "two")
        .unwrap()
        .unwrap();
    let p = mono::definition(&c, two, "two", &mut Rows(&c)).unwrap();
    assert_eq!(
        (p.params.clone(), p.ret.clone()),
        (vec![MTy::Int], MTy::Int)
    );
    assert_eq!(p.calls.len(), 1, "{:?}", p.calls);
    let site = &p.calls[0];
    assert_eq!(site.callee, "pred");
    // Below the name: an equal member under another name shares it.
    assert!(site.path.starts_with("body/"), "{}", site.path);
    // `two` has no requires of its own; `pred`'s body is posed under its two (V6 A19).
    assert!(
        p.assumes
            .iter()
            .all(|(at, _)| at.is_some_and(|f| p.funs[f].display == "pred"))
    );
    assert_eq!(p.assumes.len(), 2, "{:?}", p.assumes);
    assert_eq!(site.args, vec![MTy::Int]);
    let rows: Vec<&str> = site.requires.iter().map(|(r, _)| r.as_str()).collect();
    assert_eq!(rows, ["pos", "small"]);
    for (_, f) in &site.requires {
        assert_eq!(p.funs[*f].ret, MTy::Bool);
    }
    // The site wraps the call in the body; `mid`'s own body has none.
    fn sites(e: &MExpr) -> usize {
        match e {
            MExpr::Site(_, call) => 1 + sites(call),
            MExpr::Call(_, a) | MExpr::Prim(_, a) | MExpr::Ctor(_, _, a) => {
                a.iter().map(sites).sum()
            }
            _ => 0,
        }
    }
    assert_eq!(sites(&p.body), 1);
    assert!(p.funs.iter().all(|f| sites(&f.body) == 0));
}

#[test]
fn a_call_with_requires_in_a_local_function_is_a_call_site_of_the_member() {
    // The precondition query poses a site inside a lifted member over the member's own
    // parameters (LR1): the site's body is the lifted instance, its path the definition's.
    let c = cb("(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))))
(def loc (fn (n) (letrec ((f (fn (m) (pred m)))) (f n))))");
    let loc = c
        .current_member(alang_store::Kind::Term, "loc")
        .unwrap()
        .unwrap();
    let p = mono::definition(&c, loc, "loc", &mut Rows(&c)).unwrap();
    assert_eq!(p.calls.len(), 1, "{:?}", p.calls);
    let f = p.calls[0].fun.expect("in the lifted member");
    assert!(p.funs[f].lifted.is_some(), "{:?}", p.funs[f]);
    assert_eq!(p.calls[0].callee, "pred");
    assert_eq!(p.calls[0].path, "body/fn-body/bind[0]/fn-body");
    assert!(
        matches!(p.funs[f].body, MExpr::Site(0, _)),
        "{:?}",
        p.funs[f].body
    );
    // Its query assumes no rows: `loc`'s are on other parameters.
    assert!(
        p.assumes.iter().all(|(at, _)| *at != Some(f)),
        "{:?}",
        p.assumes
    );
}

#[test]
fn a_nested_letrec_captures_through_its_enclosing_member() {
    let c = cb("(def nest (fn (k xs) (letrec ((outer (fn (ys) (match ys ((Nil) k)
        ((Cons y r) (letrec ((inner (fn (zs) (match zs ((Nil) k) ((Cons _ q) (+ y (inner q))))))) (+ (inner r) (outer r)))))))) (outer xs))))
(def halfsum (fn (xs) (letrec ((go (fn (ys) (match ys ((Nil) 0) ((Cons y r) (+ (/ y 2) (go r))))))) (go xs))))
(law nest-nil (fn (k) (eq (nest k (Nil)) k)))
(law halfsum-self (fn (xs) (>= (halfsum xs) (halfsum xs))))");
    let p = attempt(&c, "nest-nil").unwrap_or_else(|e| panic!("{e:?}"));
    let names: Vec<&str> = p.funs.iter().map(|f| f.display.as_str()).collect();
    assert_eq!(names, ["nest", "nest/0", "nest/0/0<Int>"]);
    // `inner` captures `k` (which `outer` captured) and `y`, outermost first.
    assert_eq!(p.funs[2].params.len(), 3);
    let MExpr::Match(_, _, arms) = &p.funs[1].body else {
        panic!("{:?}", p.funs[1].body)
    };
    let MExpr::Prim(_, calls) = &arms[1].1 else {
        panic!("{:?}", arms[1].1)
    };
    assert!(
        matches!(&calls[0], MExpr::Call(2, a) if matches!(a[..], [MExpr::Var(3), MExpr::Var(1), MExpr::Var(0)])),
        "{calls:?}"
    );
    // A division in a member is a site of its lifted instance, at its path in the definition.
    let p = attempt(&c, "halfsum-self").unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(p.sites.len(), 1);
    assert_eq!(p.sites[0].fun, Some(1));
    assert_eq!(
        p.sites[0].path,
        "halfsum/body/fn-body/bind[0]/fn-body/arm[1]/rhs/arg[0]: (/ y 2)"
    );
}

const TAG: &str = "(effect Tag (tag : (-> Int Int)) (law same-tag (fn (x) (eq (tag x) (tag x)))))";

fn reason(c: &Codebase, law: &str) -> String {
    match attempt(c, law) {
        Ok(_) => panic!("{law} was attempted"),
        Err(NotAttempted(r)) => r,
    }
}

#[test]
fn a_tail_resumptive_handler_is_eliminated() {
    let c = cb(&format!(
        "{TAG}\n(def with-double (fn (th) (handle (th unit) (tag (n k) (k (* 2 n))))))\n\
         (conforms with-double Tag)"
    ));
    let p = attempt(&c, "with-double/same-tag").unwrap();
    assert_eq!(p.params, [MTy::Int]);
    assert!(p.funs.is_empty(), "{:?}", p.funs);
    // A return clause is applied to the body's result.
    let c = cb(&format!(
        "{TAG}\n(def with-id (fn (th) (handle (th unit) (tag (n k) (k n)) (return (b) (not (not b))))))\n\
         (conforms with-id Tag)"
    ));
    attempt(&c, "with-id/same-tag").unwrap();
}

#[test]
fn a_clause_that_is_not_tail_resumptive_stays_refused() {
    // Returning without resuming.
    let c = cb(&format!(
        "{TAG}\n(def with-abort (fn (th) (handle (th unit) (tag (n k) false) (return (b) b))))\n\
         (conforms with-abort Tag)"
    ));
    assert_eq!(
        reason(&c, "with-abort/same-tag"),
        "uses a handler in with-abort"
    );
    // Resuming twice: `k` is free in the resumed value.
    let c = cb(&format!(
        "{TAG}\n(def with-twice (fn (th) (handle (th unit) (tag (n k) (k (if (k n) 1 2))) (return (b) b))))\n\
         (conforms with-twice Tag)"
    ));
    assert_eq!(
        reason(&c, "with-twice/same-tag"),
        "uses a handler in with-twice"
    );
}

#[test]
fn an_operation_performed_through_a_helper_stays_refused() {
    let c = cb(&format!(
        "{TAG}\n(def with-double (fn (th) (handle (th unit) (tag (n k) (k (* 2 n))))))\n\
         (def tag-twice (fn (x) (tag (tag x))))\n\
         (effect-law Tag via-helper (fn (x) (eq (tag-twice x) (tag (tag x)))))\n\
         (conforms with-double Tag)"
    ));
    assert_eq!(
        reason(&c, "with-double/via-helper"),
        "uses a handler in with-double"
    );
    // Its other law is still eliminated.
    attempt(&c, "with-double/same-tag").unwrap();
}

#[test]
fn an_operation_without_arguments_is_eliminated() {
    let c = cb(
        "(effect Zero (zero : (-> Int)) (law zero-zero (fn () (eq (zero) (zero)))))\n\
         (def with-zero (fn (th) (handle (th unit) (zero (k) (k 0)))))\n\
         (conforms with-zero Zero)",
    );
    attempt(&c, "with-zero/zero-zero").unwrap();
}

#[test]
fn bodies_outside_the_fragment_stay_refused() {
    const DOUBLE: &str = "(def with-double (fn (th) (handle (th unit) (tag (n k) (k (* 2 n))))))";
    for (law, body) in [
        // The operation as a value.
        ("as-value", "(fn (x) (let ((f tag)) (eq (f x) (f x))))"),
        // A handler of its own.
        (
            "inner-handler",
            "(fn (x) (eq (handle (tag x) (tag (n k) (k n))) (tag x)))",
        ),
        // A local recursive function performing the operation.
        (
            "inner-letrec",
            "(fn (x) (letrec ((f (fn (y) (tag y)))) (eq (f x) (f x))))",
        ),
    ] {
        let c = cb(&format!(
            "{TAG}\n{DOUBLE}\n(effect-law Tag {law} {body})\n(conforms with-double Tag)"
        ));
        assert_eq!(
            reason(&c, &format!("with-double/{law}")),
            "uses a handler in with-double",
            "{law}"
        );
    }
    // A partial application: the operation is applied to fewer arguments than it takes.
    let c = cb(
        "(effect Sub (sub : (-> Int Int Int)) (law partial (fn (a b) (let ((f (sub a))) (eq (f b) (f b))))))\n\
         (def with-minus (fn (th) (handle (th unit) (sub (x y k) (k (- x y))))))\n\
         (conforms with-minus Sub)",
    );
    assert_eq!(
        reason(&c, "with-minus/partial"),
        "uses a handler in with-minus"
    );
}

#[test]
fn a_clause_or_return_clause_using_the_thunk_stays_refused() {
    for (h, def) in [
        (
            "with-th-clause",
            "(def with-th-clause (fn (th) (handle (th unit) (tag (n k) (k (let ((f th)) n))))))",
        ),
        (
            "with-th-return",
            "(def with-th-return (fn (th) (handle (th unit) (tag (n k) (k n)) (return (b) (let ((f th)) b)))))",
        ),
    ] {
        let c = cb(&format!("{TAG}\n{def}\n(conforms {h} Tag)"));
        assert_eq!(
            reason(&c, &format!("{h}/same-tag")),
            format!("uses a handler in {h}")
        );
    }
}

#[test]
fn a_definition_passing_a_function_with_requires_is_not_attempted() {
    // V5.1 P-1: `map`'s copy calls `pred`, but that call is no site of `all-pred`, so nothing
    // would check `pred`'s rows there. A function without rows is specialised as usual.
    let c = cb("(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))))
(def dec (fn (n) (- n 2)))
(def all-pred (fn (xs) (map pred xs)))
(def all-dec (fn (xs) (map dec xs)))");
    let member = |n| {
        c.current_member(alang_store::Kind::Term, n)
            .unwrap()
            .unwrap()
    };
    assert_eq!(
        mono::definition(&c, member("all-pred"), "all-pred", &mut Rows(&c))
            .unwrap_err()
            .0,
        "passes pred, which has requires rows, as a function argument in all-pred"
    );
    let p = mono::definition(&c, member("all-dec"), "all-dec", &mut Rows(&c)).unwrap();
    assert!(
        p.funs.iter().any(|f| f.display == "map<Int,Int>{dec}"),
        "{:?}",
        p.funs.iter().map(|f| &f.display).collect::<Vec<_>>()
    );
}

#[test]
fn a_function_argument_outside_the_fragment_names_itself() {
    // V5.1 P-1: a builtin outside the whitelist passed as an argument is the offender, rather
    // than the call it is passed to.
    let c = cb("(law ih (fn (xs) (eq (map hash xs) (map hash xs))))
(law sl (fn (xs) (eq (map string-length xs) (map string-length xs))))
(law ic (fn (xs) (eq (map int->char xs) (map int->char xs))))");
    let why = |l| attempt(&c, l).unwrap_err().0;
    assert_eq!(why("ih"), "uses `hash` in ih");
    // V5.1 item 1: `int->char` is whitelisted, so it is a known function argument, and its
    // site is in `map`'s copy.
    let p = attempt(&c, "ic").unwrap_or_else(|n| panic!("{n:?}"));
    assert!(!p.sites.is_empty());
    assert!(
        p.sites
            .iter()
            .all(|s| s.kind == SiteKind::IntToChar && s.fun.is_some())
    );
    // A String list input is refused at the input, before the argument is reached.
    assert_eq!(why("sl"), "uses String in sl");
}

#[test]
fn a_definition_passing_a_function_to_a_callee_with_requires_is_not_attempted() {
    // V5.1 P-1: `twice`'s copy has none of `twice`'s parameters, so its rows can be posed
    // neither at the call site (A12) nor under its divisions (A19), and its calls of the
    // argument would go unchecked. Directly or through `mid`, not attempted.
    let c = cb("(def twice (fn (f n) (f (f n))))
(spec twice : (-> (-> Int Int) Int Int) (requires pos (fn (f n) (> n 0))))
(def dec (fn (n) (- n 2)))
(def direct (fn (n) (twice dec n)))
(def mid (fn (n) (twice dec (+ n 1))))
(def through (fn (n) (+ (mid n) 1)))");
    let member = |n| {
        c.current_member(alang_store::Kind::Term, n)
            .unwrap()
            .unwrap()
    };
    let why = |n| {
        mono::definition(&c, member(n), n, &mut Rows(&c))
            .unwrap_err()
            .0
    };
    assert_eq!(
        why("direct"),
        "passes a function argument to twice, which has requires rows, in direct"
    );
    assert_eq!(
        why("through"),
        "passes a function argument to twice, which has requires rows, in mid"
    );
}

#[test]
fn a_definition_whose_lambda_argument_calls_a_callee_with_requires_is_not_attempted() {
    // V5.1 P-1: a lambda lifted from a definition's own body is not that body, so its call of
    // `pred` would be no call site (A12) and `pred`'s rows would go unchecked.
    let c = cb("(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))))
(def dec (fn (n) (- n 2)))
(def all-pred (fn (xs) (map (fn (x) (pred x)) xs)))
(def all-dec (fn (k xs) (map (fn (x) (dec (+ x k))) xs)))");
    let member = |n| {
        c.current_member(alang_store::Kind::Term, n)
            .unwrap()
            .unwrap()
    };
    assert_eq!(
        mono::definition(&c, member("all-pred"), "all-pred", &mut Rows(&c))
            .unwrap_err()
            .0,
        "calls pred, which has requires rows, inside a function argument in all-pred"
    );
    let p = mono::definition(&c, member("all-dec"), "all-dec", &mut Rows(&c)).unwrap();
    assert!(p.funs.iter().any(|f| f.lambda), "{:?}", p.funs);
}

#[test]
fn a_lambda_reaching_a_diverging_callee_is_refused_until_assumed() {
    // V5.1 P-1: a lifted lambda's callees are its enclosing body's (A2).
    let law = "(law ls (fn (xs) (eq (map (fn (x) (spin x)) xs) xs)))";
    let c = cb(law);
    assert_eq!(attempt(&c, "ls").unwrap_err().0, "may not terminate: spin");
    let c = cb(&format!("(assume-total spin)\n{law}"));
    let p = attempt(&c, "ls").unwrap_or_else(|n| panic!("{n:?}"));
    assert!(
        p.assumed
            .iter()
            .any(|(_, m)| p.funs.iter().any(|f| f.member == *m && f.display == "spin")),
        "{:?}",
        p.assumed
    );
}

#[test]
fn a_definition_whose_nested_lambda_calls_a_callee_with_requires_is_not_attempted() {
    // V5.1 P-1: the inner lambda is lifted from the outer one's body, not the definition's,
    // and is refused all the same.
    let c = cb("(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))))
(def nest (fn (xs) (map (fn (x) (length (map (fn (y) (pred y)) (Cons x (Nil))))) xs)))");
    let m = c
        .current_member(alang_store::Kind::Term, "nest")
        .unwrap()
        .unwrap();
    assert_eq!(
        mono::definition(&c, m, "nest", &mut Rows(&c))
            .unwrap_err()
            .0,
        "calls pred, which has requires rows, inside a function argument in nest"
    );
}

/// Every callee's spec props are its interface (V6 A6), for the axiom test below.
struct Props<'a>(&'a Codebase);

impl mono::Specs for Props<'_> {
    fn interface(&mut self, callee: alang_store::MemberRef) -> Option<Vec<alang_store::PropInfo>> {
        let name = self.0.term_name(&callee.hash, callee.idx).unwrap();
        let ps: Vec<_> = self
            .0
            .props()
            .unwrap()
            .into_iter()
            .filter(|p| p.target.as_deref() == Some(name.as_str()))
            .collect();
        (!ps.is_empty()).then_some(ps)
    }

    fn requires(&mut self, _: alang_store::MemberRef) -> Vec<(String, alang_store::MemberRef)> {
        Vec::new()
    }
}

#[test]
fn a_lambda_in_an_axiom_is_lifted_in_the_axiom() {
    // V5.1 P-1: `add2`'s prop passes a lambda calling `self`; as an axiom of the abstracted
    // `add2`, its lambda calls the opaque instance.
    let c = cb("(def add2 (fn (n) (+ n 2)))
(spec add2 : (-> Int Int)
  (prop via-map (fn (n) (eq (map (fn (x) (add2 x)) (Cons n (Nil))) (Cons (+ n 2) (Nil))))))
(law uses (fn (n) (eq (add2 n) (+ n 2))))");
    let p = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == "uses")
        .unwrap();
    let prog = mono::property_with(&c, p.member, &p.name, None, &mut Props(&c))
        .unwrap_or_else(|n| panic!("{n:?}"));
    assert_eq!(prog.axioms.len(), 1, "{:?}", prog.axioms);
    let lam = prog
        .funs
        .iter()
        .find(|f| f.lambda)
        .expect("the axiom's lambda");
    assert!(lam.display.starts_with("add2/via-map/fn@"), "{lam:?}");
    let add2 = prog
        .funs
        .iter()
        .position(|f| f.opaque)
        .expect("add2 abstracted");
    assert!(
        matches!(&lam.body, MExpr::Call(f, _) if *f == add2),
        "{:?}",
        lam.body
    );
}

#[test]
fn each_axiom_lifts_its_own_lambdas() {
    // Identical prop text on two specs is one prop member (its subject is a lambda
    // parameter), so both axioms walk the same body. Each lifts its own lambda, calling its
    // own callee: c2's axiom must not reuse the lambda lifted under c1's.
    let c = cb("(def app (fn (f x) (f x)))
(def c1 (fn (x) (+ x 1)))
(def c2 (fn (x) (+ x 2)))
(spec c1 : (-> Int Int) (prop p (fn (x) (eq (app (fn (y) (c1 y)) x) (c1 x)))))
(spec c2 : (-> Int Int) (prop p (fn (x) (eq (app (fn (y) (c2 y)) x) (c2 x)))))
(law bad (fn (x) (if (eq x 123456789) (eq (c1 x) (c2 x)) true)))");
    let p = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == "bad")
        .unwrap();
    let prog = mono::property_with(&c, p.member, &p.name, None, &mut Props(&c))
        .unwrap_or_else(|n| panic!("{n:?}"));
    assert_eq!(prog.axioms.len(), 2, "{:?}", prog.axioms);
    assert_eq!(prog.axioms[0].prop, prog.axioms[1].prop);
    let mut seen = Vec::new();
    for a in &prog.axioms {
        // The axiom calls `app`'s copy specialised to its lambda, which calls its callee.
        let body = format!("{:?}", a.body);
        let lams: Vec<usize> = prog
            .funs
            .iter()
            .enumerate()
            .filter(|(g, _)| body.contains(&format!("Call({g}, ")))
            .flat_map(|(_, f)| f.fns.iter())
            .filter_map(|(_, k)| match k {
                mono::FnKey::Lambda(l) => Some(*l),
                _ => None,
            })
            .collect();
        assert_eq!(lams.len(), 1, "{}: {:?}", a.name, prog.funs);
        let callee = prog
            .funs
            .iter()
            .position(|f| f.opaque && f.member == a.callee)
            .unwrap();
        assert!(
            matches!(&prog.funs[lams[0]].body, MExpr::Call(f, _) if *f == callee),
            "{}: {:?}",
            a.name,
            prog.funs[lams[0]]
        );
        seen.push(lams[0]);
    }
    assert_ne!(seen[0], seen[1]);
}

/// Each callee's spec props as its interface and its requires rows (V5.1 item 3).
struct Both<'a>(&'a Codebase);

impl mono::Specs for Both<'_> {
    fn interface(&mut self, callee: alang_store::MemberRef) -> Option<Vec<alang_store::PropInfo>> {
        Props(self.0).interface(callee)
    }

    fn requires(
        &mut self,
        callee: alang_store::MemberRef,
    ) -> Vec<(String, alang_store::MemberRef)> {
        Rows(self.0).requires(callee)
    }
}

const PER: &str = "(def per (fn (n) (/ 100 n)))
(spec per : (-> Int Int) (requires nonzero (fn (n) (not (eq n 0)))))
(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))))";

fn property_with(c: &Codebase, law: &str) -> Result<mono::Program, NotAttempted> {
    let p = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == law)
        .unwrap();
    mono::property_with(c, p.member, &p.name, None, &mut Both(c))
}

#[test]
fn only_an_instance_with_obligation_sites_assumes_its_requires() {
    // V5.1 item 3: `per` divides, so its row is assumed in its body and both its calls are
    // call obligations; `pred` has no site, so it assumes nothing and its call is unchecked.
    let c = cb(&format!(
        "{PER}\n(law l (fn (n) (eq (+ (per n) (pred n)) (per (pred n)))))"
    ));
    let p = property_with(&c, "l").unwrap_or_else(|n| panic!("{n:?}"));
    let per = p.funs.iter().position(|f| f.display == "per").unwrap();
    assert_eq!(p.assumes.len(), 1, "{:?}", p.assumes);
    assert_eq!(p.assumes[0].0, Some(per));
    assert_eq!(p.calls.len(), 4, "{:?}", p.calls);
    assert_eq!(p.obligation_calls.len(), 2, "{:?}", p.obligation_calls);
    for &s in &p.obligation_calls {
        let call = &p.calls[s];
        assert_eq!(
            (call.target, call.fun, call.callee.as_str()),
            (per, None, "per")
        );
        assert_eq!(call.requires.len(), 1);
        assert_eq!(call.requires[0].0, "nonzero");
    }
    // Without requires rows (`property`), nothing changes.
    let plain = attempt(&c, "l").unwrap();
    assert!(plain.assumes.is_empty() && plain.calls.is_empty());
    assert!(plain.obligation_calls.is_empty());
}

#[test]
fn a_call_of_an_assumed_instance_in_an_axiom_declines() {
    // V5.1 item 3: `add1`'s prop, an axiom here, calls `per`, whose row `l` assumes: the
    // axiom's call would need an obligation of its own, so the program is not attempted.
    let c = cb(&format!(
        "{PER}
(def add1 (fn (n) (+ n 1)))
(spec add1 : (-> Int Int) (prop p (fn (n) (eq (add1 (per 5)) (+ (per 5) 1)))))
(law l (fn (n) (eq (add1 (per 4)) 26)))"
    ));
    let why = property_with(&c, "l").unwrap_err().0;
    assert!(
        why.starts_with("a call may break per/nonzero at add1/p/")
            && why.ends_with("(in an axiom)"),
        "{why}"
    );
}

#[test]
fn identical_lambdas_share_one_instance_and_its_call_site() {
    // V5.1 item 3 with P-1's sharing: the second literal's call site goes with its dropped
    // copy, and the shared lambda's call is the one obligation call inside a lambda.
    let c = cb(&format!(
        "{PER}
(def app (fn (f x) (f x)))
(law twice (fn (n) (eq (app (fn (k) (if (eq k 0) 0 (per k))) n) (app (fn (k) (if (eq k 0) 0 (per k))) n))))"
    ));
    let p = property_with(&c, "twice").unwrap_or_else(|n| panic!("{n:?}"));
    let lambdas: Vec<usize> = (0..p.funs.len()).filter(|&f| p.funs[f].lambda).collect();
    assert_eq!(lambdas.len(), 1, "{:?}", p.funs);
    assert_eq!(p.calls.len(), 1, "{:?}", p.calls);
    assert_eq!(p.obligation_calls, [0]);
    assert_eq!(p.calls[0].fun, Some(lambdas[0]));
}
