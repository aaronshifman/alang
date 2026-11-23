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

type Pairs = Vec<(String, String)>;

fn run(src: &str) -> Result<Pairs, Pairs> {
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

#[test]
fn impossible_constructors_are_not_required() {
    assert_eq!(
        run(&format!(
            "{EXPR}{EVAL}(def ei : (-> (Expr Int) Int) (fn (e) (match e ((Lit n) n) \
             ((Add x y) (+ (ei x) (ei y))) ((If c a b) (if (eval c) (ei a) (ei b))))))"
        )),
        Ok(pairs(&[
            ("eval", "(forall (t) (-> (Expr t) t))"),
            ("ei", "(-> (Expr Int) Int)")
        ]))
    );
}

#[test]
fn possible_constructors_are_still_required() {
    let src = format!(
        "{EXPR}(def ei : (-> (Expr Int) Int) (fn (e) (match e ((Add x y) 0) ((If c a b) 0))))"
    );
    assert_eq!(
        run(&src),
        Err(pairs(&[("type.non_exhaustive", "ei/body/fn-body")]))
    );
    let ds = check_program(&Env::new(), &parse_program(&src).unwrap()).unwrap_err();
    assert!(ds[0].message.contains("(Lit _)"), "{}", ds[0].message);
    let src = format!(
        "{EXPR}(def ev : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((Add _ _) 0) ((If _ a _) (ev a)))))"
    );
    let ds = check_program(&Env::new(), &parse_program(&src).unwrap()).unwrap_err();
    assert_eq!(ds[0].code, "type.non_exhaustive");
    assert!(ds[0].message.contains("(BoolE _)"), "{}", ds[0].message);
}

#[test]
fn a_catch_all_after_every_possible_constructor_is_redundant() {
    assert_eq!(
        run(&format!(
            "{EXPR}(def ei : (-> (Expr Int) Int) (fn (e) (match e ((Lit n) n) ((Add _ _) 0) ((If _ _ _) 0) (_ 1))))"
        )),
        Err(pairs(&[("type.redundant_arm", "ei/body/fn-body/arm[3]")]))
    );
}

#[test]
fn writing_an_impossible_constructor_is_a_type_error() {
    assert_eq!(
        run(&format!(
            "{EXPR}(def ei : (-> (Expr Int) Int) (fn (e) (match e ((BoolE b) 0) (_ 1))))"
        )),
        Err(pairs(&[("type.mismatch", "ei/body/fn-body/arm[0]/pat")]))
    );
}

#[test]
fn existentials_can_be_used_inside_their_arm() {
    // Lives in Task 4: before it, exhaustiveness cannot compute an existential constructor's fields.
    assert_eq!(
        run(&format!(
            "{SHOWABLE}(def describe (fn (s) (match s ((MkShowable x f) (f x)))))\n\
             (def things (MkShowable 42 (fn (n) (show n))))"
        )),
        Ok(pairs(&[
            ("describe", "(-> Showable String)"),
            ("things", "Showable")
        ]))
    );
}

#[test]
fn existential_columns_are_never_complete() {
    assert_eq!(
        run(&format!(
            "{SHOWABLE}(def k (fn (s) (match s ((MkShowable _ _) 1))))"
        )),
        Ok(pairs(&[("k", "(-> Showable Int)")]))
    );
}
