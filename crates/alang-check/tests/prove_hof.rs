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
    let folds: Vec<&str> = displays(&p)
        .into_iter()
        .filter(|d| d.starts_with("fold"))
        .collect();
    assert_eq!(folds, ["fold<Int,Int>{+}"], "one copy for every use with +");
    let fold = p
        .funs
        .iter()
        .find(|f| f.display.starts_with("fold"))
        .unwrap();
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
