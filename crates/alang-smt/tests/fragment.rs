//! The fragment check (A1–A6): which properties are attempted, and the reasons for the rest.
//! No solver is needed.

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
    assert_eq!(why("l1"), "uses a function value in l1");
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
(law p6 (fn (n) (eq (add n 1) (+ 1 n))))");
    let why = |l| attempt(&c, l).unwrap_err().0;
    assert_eq!(why("p1"), "uses a function value in p1");
    assert_eq!(why("p2"), "uses a function value in p2");
    assert_eq!(why("p3"), "uses a polymorphic let in p3");
    assert_eq!(why("p4"), "uses `int->char` in p4");
    assert_eq!(why("p5"), "uses Float in p5");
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
    assert_eq!(p.sites.len(), 2);
    assert!(
        p.sites
            .iter()
            .any(|s| s.fun.is_none() && s.path.starts_with("halves")),
        "{:?}",
        p.sites
    );
    assert!(
        p.sites
            .iter()
            .any(|s| s.fun.is_some() && s.path.starts_with("halve")),
        "{:?}",
        p.sites
    );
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
    let c = cb("(law len-append (fn (a b) (eq (length (append a b)) (+ (length a) (length b)))))");
    let a = format!("{:?}", attempt(&c, "len-append").unwrap());
    let b = format!("{:?}", attempt(&c, "len-append").unwrap());
    assert_eq!(a, b);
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
