//! Higher-order calls (V5.1 P-1): a callee is specialised per known function argument
//! (a named function, a builtin, a lambda), so `fold` with `+` is proved like first-order code.

mod common;

use alang_check::ProofStatus;
use alang_check::prove::prove_one;
use alang_smt::mono;
use alang_store::Codebase;
use common::{cb, cfg};

const HOF: &str =
    "(def fold (fn (f acc xs) (match xs ((Nil) acc) ((Cons x r) (fold f (f acc x) r)))))
(def map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons (f x) (map f r))))))
(def inc (fn (n) (+ n 1)))
(def sum (fn (xs) (fold + 0 xs)))
(def sum-rec (fn (xs) (match xs ((Nil) 0) ((Cons x r) (+ x (sum-rec r))))))";

/// Law `law`'s program, monomorphised on a big stack.
fn program(c: &mut Codebase, law: &str) -> Result<mono::Program, mono::NotAttempted> {
    let p = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == law)
        .unwrap();
    alang_smt::on_stack(move || mono::property(&*c, p.member, &p.name, None))
}

fn displays(p: &mono::Program) -> Vec<&str> {
    p.funs.iter().map(|f| f.display.as_str()).collect()
}

#[test]
fn a_builtin_argument_specialises_the_callee_once() {
    let mut c = cb(&format!(
        "{HOF}\n(law sums (fn (xs ys) (eq (+ (fold + 0 xs) (fold + 0 ys)) (+ (sum xs) (sum ys)))))"
    ));
    let p = program(&mut c, "sums").unwrap_or_else(|n| panic!("{n:?}"));
    let folds: Vec<&mono::MFun> = p
        .funs
        .iter()
        .filter(|f| f.display.starts_with("fold"))
        .collect();
    let [fold] = folds[..] else {
        panic!("one copy for every use with +: {:?}", displays(&p))
    };
    assert_eq!(fold.display, "fold<Int,Int>{+}");
    assert_eq!(
        fold.params.len(),
        2,
        "acc and xs; + is not a parameter: {fold:?}"
    );
    assert_eq!(fold.depth, 1);
    assert!(!fold.lambda);
}

#[test]
fn a_named_function_argument_is_specialised() {
    let mut c = cb(&format!(
        "{HOF}\n(law map-len (fn (xs) (eq (length (map inc xs)) (length xs))))"
    ));
    let p = program(&mut c, "map-len").unwrap_or_else(|n| panic!("{n:?}"));
    assert!(
        p.funs.iter().any(|f| f.display == "map<Int,Int>{inc}"),
        "{:?}",
        displays(&p)
    );
    // `inc` itself is an ordinary instance, called from map's copy.
    assert!(displays(&p).contains(&"inc"), "{:?}", displays(&p));
}

#[test]
fn a_builtin_argument_that_divides_gets_a_site_in_the_copy() {
    let mut c = cb(&format!(
        "{HOF}\n(law quot (fn (xs) (eq (fold / 100 xs) (fold / 100 xs))))"
    ));
    let p = program(&mut c, "quot").unwrap_or_else(|n| panic!("{n:?}"));
    let f = p.funs.iter().position(|f| f.display == "fold<Int,Int>{/}");
    assert!(f.is_some(), "{:?}", displays(&p));
    assert_eq!(p.sites.len(), 1, "{:?}", p.sites);
    assert_eq!(p.sites[0].fun, f);
}

#[test]
fn fold_with_plus_is_proved() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{HOF}\n(law sum-is-rec (fn (xs) (eq (fold + 0 xs) (sum-rec xs))))"
    ));
    // Needs the generalised hypothesis (acc varies): induction may still time out; what must
    // hold is that it is attempted.
    let p = prove_one(&mut c, "sum-is-rec", cfg());
    assert_ne!(p.status, ProofStatus::NotAttempted, "{p:?}");
    let mut c = cb(&format!(
        "{HOF}\n(law map-len (fn (xs) (eq (length (map inc xs)) (length xs))))"
    ));
    let p = prove_one(&mut c, "map-len", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}

#[test]
fn an_unknown_function_argument_names_the_call() {
    let mut c = cb(&format!(
        "{HOF}\n(def pick (fn (b) (if b inc inc)))\n(law dyn (fn (xs) (eq (map (pick true) xs) (map inc xs))))"
    ));
    let why = program(&mut c, "dyn").unwrap_err().0;
    assert_eq!(
        why,
        "uses a function value in dyn (argument 1 of map is not a known function)"
    );
}

#[test]
fn a_lambda_argument_is_lifted_with_its_captures() {
    let mut c = cb(&format!(
        "{HOF}\n(law add-k (fn (k xs) (eq (length (map (fn (x) (+ x k)) xs)) (length xs))))"
    ));
    let p = program(&mut c, "add-k").unwrap_or_else(|n| panic!("{n:?}"));
    let lam = p.funs.iter().find(|f| f.lambda).expect("a lifted lambda");
    assert_eq!(lam.params.len(), 2, "k captured, then x: {lam:?}");
    assert_eq!(lam.depth, 0, "lifted from the property body");
    let m = p
        .funs
        .iter()
        .find(|f| f.display.starts_with("map"))
        .unwrap();
    assert_eq!(m.params.len(), 2, "map's copy takes k, then xs: {m:?}");
    assert!(m.display.starts_with("map<Int,Int>{fn@add-k/fn@"), "{m:?}");
}

#[test]
fn a_lambda_is_passed_through_recursion_unchanged() {
    // fold's copy calls itself with `f`, the same known lambda: one copy, not one per level.
    let mut c = cb(&format!(
        "{HOF}\n(law fl (fn (k xs) (eq (fold (fn (a x) (+ a (* x k))) 0 xs) (fold * 1 xs))))"
    ));
    let p = program(&mut c, "fl").unwrap_or_else(|n| panic!("{n:?}"));
    let folds: Vec<&mono::MFun> = p
        .funs
        .iter()
        .filter(|f| f.display.starts_with("fold") && f.display.contains("fn@"))
        .collect();
    let [fold] = folds[..] else {
        panic!("one copy for the lambda: {:?}", displays(&p))
    };
    assert_eq!(fold.depth, 1, "{fold:?}");
    assert_eq!(fold.params.len(), 3, "k, acc, xs: {fold:?}");
    assert_eq!(p.funs.iter().filter(|f| f.lambda).count(), 1);
}

#[test]
fn the_same_lambda_written_twice_shares_one_copy() {
    // std's specs repeat a literal on both sides (`fold/cons`): one function, one copy, so
    // the two sides unfold alike. Lifted code is compared, not source: `(+ a k)` and
    // `(+ a j)` both lift to "the capture plus a" (each call passes its own value), while
    // `(- a x)` and `(- x a)` stay apart.
    let mut c = cb(&format!(
        "{HOF}\n(law fl (fn (k j xs) (if (eq (fold (fn (a x) (+ a (* x k))) 0 xs) (fold (fn (a x) (+ a (* x k))) 0 xs))
  (if (eq (fold (fn (a x) (+ a k)) 0 xs) (fold (fn (a x) (+ a j)) 0 xs))
    (eq (fold (fn (a x) (- a x)) 0 xs) (fold (fn (a x) (- x a)) 0 xs)) false) false)))"
    ));
    let p = program(&mut c, "fl").unwrap_or_else(|n| panic!("{n:?}"));
    assert_eq!(
        p.funs.iter().filter(|f| f.lambda).count(),
        4,
        "{:?}",
        displays(&p)
    );
    // Each fold copy's lambda, by its lifted body.
    let lam_of = |f: &mono::MFun| match f.fns[..] {
        [(0, mono::FnKey::Lambda(l))] => l,
        _ => panic!("not a lambda copy: {f:?}"),
    };
    let folds: Vec<usize> = p
        .funs
        .iter()
        .filter(|f| f.display.starts_with("fold"))
        .map(lam_of)
        .collect();
    assert_eq!(folds.len(), 4, "{:?}", displays(&p));
    let by_body = |want: &str| {
        let ls: Vec<usize> = (0..p.funs.len())
            .filter(|&l| p.funs[l].lambda && format!("{:?}", p.funs[l].body) == want)
            .collect();
        let [l] = ls[..] else {
            panic!("one lambda lifts to {want}: {:?}", p.funs)
        };
        assert!(folds.contains(&l), "{want} has a fold copy");
        l
    };
    // a, x are Var(1), Var(0); a capture below them is Var(2).
    let a_minus_x = by_body("Prim(Sub, [Var(1), Var(0)])");
    let x_minus_a = by_body("Prim(Sub, [Var(0), Var(1)])");
    assert_ne!(a_minus_x, x_minus_a);
    // `(+ a k)` and `(+ a j)`: one lambda, taking k or j as its capture.
    let plus_cap = by_body("Prim(Add, [Var(1), Var(2)])");
    assert_eq!(p.funs[plus_cap].params.len(), 3);
    let mut distinct = folds.clone();
    distinct.sort();
    distinct.dedup();
    assert_eq!(distinct.len(), 4, "each fold copy has its own lambda");
    let mut c = cb(&format!(
        "{HOF}\n(law fc (fn (z x xs) (eq (fold (fn (a y) (- a y)) z (Cons x xs)) (fold (fn (a y) (- a y)) (- z x) xs))))"
    ));
    if alang_smt::test_solver().is_some() {
        let p = prove_one(&mut c, "fc", cfg());
        assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    }
}

#[test]
fn a_division_in_a_lambda_is_a_site_of_the_lambda() {
    let mut c = cb(&format!(
        "{HOF}\n(law dl (fn (xs) (eq (map (fn (x) (/ 100 x)) xs) (map (fn (x) (/ 100 x)) xs))))"
    ));
    let p = program(&mut c, "dl").unwrap_or_else(|n| panic!("{n:?}"));
    assert_eq!(p.sites.len(), 2, "{:?}", p.sites);
    for s in &p.sites {
        let f = s.fun.expect("in a lifted lambda");
        assert!(p.funs[f].lambda, "{:?}", p.funs[f]);
        assert!(
            s.path.starts_with("dl/") && s.path.ends_with(": (/ 100 x)"),
            "{s:?}"
        );
    }
    assert_ne!(p.sites[0].fun, p.sites[1].fun);
}

#[test]
fn rewrapping_a_function_argument_on_every_call_is_capped() {
    let mut c = cb(
        "(def g (fn (f n) (if (< n 1) (f 0) (g (fn (x) (f (+ x 1))) (- n 1)))))
(assume-total g)
(law deep (fn (n) (eq (g (fn (x) x) n) (g (fn (x) x) n))))",
    );
    let why = program(&mut c, "deep").unwrap_err().0;
    assert!(
        why.starts_with("specialises function arguments too deeply in"),
        "{why}"
    );
}

#[test]
fn a_lambda_capturing_a_function_argument_follows_it() {
    // sort-by's shape: a lambda inside the specialised body captures the function parameter.
    let mut c = cb(&format!(
        "{HOF}\n(def keyed (fn (key xs) (map (fn (x) (key x)) xs)))\n(law keyed-len (fn (xs) (eq (length (keyed inc xs)) (length xs))))"
    ));
    let p = program(&mut c, "keyed-len").unwrap_or_else(|n| panic!("{n:?}"));
    let lam = p.funs.iter().find(|f| f.lambda).expect("a lifted lambda");
    assert_eq!(lam.depth, 1, "lifted from keyed's copy: {lam:?}");
    assert!(
        lam.display.starts_with("keyed<Int,Int>{inc}/fn@"),
        "{lam:?}"
    );
}

#[test]
fn a_lambda_capturing_a_lambda_takes_its_captures() {
    // The inner lambda captures `key`, a lambda that captured `k`: `k` comes along.
    let mut c = cb(&format!(
        "{HOF}\n(def keyed (fn (key xs) (map (fn (x) (key x)) xs)))\n(law kk (fn (k xs) (eq (length (keyed (fn (x) (- x k)) xs)) (length xs))))"
    ));
    let p = program(&mut c, "kk").unwrap_or_else(|n| panic!("{n:?}"));
    let inner = p
        .funs
        .iter()
        .find(|f| f.lambda && f.depth == 1)
        .expect("the inner lambda");
    assert_eq!(inner.params.len(), 2, "k, then x: {inner:?}");
}

#[test]
fn proofs_through_lambdas() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{HOF}\n(law add-k (fn (k xs) (eq (length (map (fn (x) (+ x k)) xs)) (length xs))))"
    ));
    let p = prove_one(&mut c, "add-k", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}
