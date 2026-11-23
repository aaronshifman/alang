#![allow(clippy::result_large_err)]

use alang_syntax::parse_program;
use alang_types::*;

const EXPR: &str = "(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))) \
                    (Add : (-> (Expr Int) (Expr Int) (Expr Int))) \
                    (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))))\n";

const EVAL: &str = "(def eval : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) b) \
                    ((Add x y) (+ (eval x) (eval y))) ((If c a b) (if (eval c) (eval a) (eval b))))))\n";

const SHOWABLE: &str =
    "(data Showable (MkShowable : (forall (a) (-> a (-> a String) Showable))))\n";

fn run(src: &str) -> Result<Vec<(String, String)>, Vec<(String, String)>> {
    match check_program(&Env::new(), &parse_program(src).unwrap()) {
        Ok(c) => Ok(c
            .defs
            .iter()
            .map(|d| (d.name.clone(), type_text(&d.scheme.to_surface())))
            .collect()),
        Err(ds) => {
            let mut v: Vec<(String, String)> = ds
                .into_iter()
                .map(|d| (d.code, d.path.unwrap_or_default()))
                .collect();
            v.sort();
            Err(v)
        }
    }
}

fn pairs(v: &[(&str, &str)]) -> Vec<(String, String)> {
    v.iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect()
}

#[test]
fn the_typed_expression_evaluator_checks() {
    assert_eq!(
        run(&format!(
            "{EXPR}{EVAL}(def prog (If (BoolE true) (Add (Lit 1) (Lit 2)) (Lit 0)))\n(def result (eval prog))"
        )),
        Ok(pairs(&[
            ("eval", "(forall (t) (-> (Expr t) t))"),
            ("prog", "(Expr Int)"),
            ("result", "Int"),
        ]))
    );
}

#[test]
fn gadt_construction_is_typed_by_the_constructor_signature() {
    assert_eq!(
        run(&format!("{EXPR}(def bad (Add (Lit 1) (BoolE true)))")),
        Err(pairs(&[("type.mismatch", "bad/body/arg[1]")]))
    );
}

#[test]
fn equations_hold_only_in_their_own_arm() {
    assert_eq!(
        run(&format!(
            "{EXPR}(def bad : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) 1) \
             ((Add _ _) 0) ((If _ a _) (bad a)))))"
        )),
        Err(pairs(&[("type.mismatch", "bad/body/fn-body/arm[1]/rhs")]))
    );
}

#[test]
fn unannotated_gadt_matches_need_an_annotation() {
    assert_eq!(
        run(&format!(
            "{EXPR}(def ev (fn (e) (match e ((Lit n) n) (_ 0))))"
        )),
        Err(pairs(&[(
            "type.gadt_needs_annotation",
            "ev/body/fn-body/arm[0]/pat"
        )]))
    );
}

#[test]
fn non_refining_constructors_need_no_annotation() {
    assert_eq!(
        run(&format!(
            "{EXPR}(def cond-of (fn (e) (match e ((If c _ _) c) (_ (BoolE true)))))"
        )),
        Ok(pairs(&[(
            "cond-of",
            "(forall (a) (-> (Expr a) (Expr Bool)))"
        )]))
    );
}

#[test]
fn existentials_cannot_escape() {
    assert_eq!(
        run(&format!(
            "{SHOWABLE}(def leak (fn (s) (match s ((MkShowable x _) x))))"
        )),
        Err(pairs(&[(
            "type.skolem_escape",
            "leak/body/fn-body/arm[0]/rhs"
        )]))
    );
}

#[test]
fn equations_from_one_definition_do_not_leak_into_the_next() {
    assert_eq!(
        run(&format!(
            "{EXPR}{EVAL}(def id-expr : (forall (t) (-> (Expr t) (Expr t))) (fn (e) e))\n\
             (def use (id-expr (BoolE true)))"
        )),
        Ok(pairs(&[
            ("eval", "(forall (t) (-> (Expr t) t))"),
            ("id-expr", "(forall (t) (-> (Expr t) (Expr t)))"),
            ("use", "(Expr Bool)"),
        ]))
    );
}
