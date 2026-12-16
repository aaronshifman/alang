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
            ("describe", "(-> Showable (! [io st exn div async] String))"),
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

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n";

const PAIR_EXPR: &str = "(data (Pr a b) (P a b))\n\
                         (data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))) \
                         (Add : (-> (Expr Int) (Expr Int) (Expr Int))) \
                         (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))) \
                         (PairE : (forall (a b) (-> (Expr a) (Expr b) (Expr (Pr a b))))))\n";

fn pair_eval(pair_arm: &str) -> String {
    format!(
        "{PAIR_EXPR}(def eval : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) b) \
         ((Add x y) (+ (eval x) (eval y))) ((If c a b) (if (eval c) (eval a) (eval b))) {pair_arm})))"
    )
}

#[test]
fn refining_constructor_variables_are_rigid_in_the_arm() {
    // Under `t := List a`, the arm cannot choose `a := Int`.
    assert_eq!(
        run(&format!(
            "{LIST}(data (E t) (ListE : (forall (a) (E (List a)))))\n\
             (def f : (forall (t) (-> (E t) t)) (fn (e) (match e ((ListE) (Cons 1 (Nil))))))"
        )),
        Err(pairs(&[("type.mismatch", "f/body/fn-body/arm[0]/rhs")]))
    );
}

#[test]
fn refining_constructor_fields_are_rigid_in_the_arm() {
    // Under `t := Box x`, the field `v : x` is not an Int.
    assert_eq!(
        run(
            "(data (Box a) (B a))\n(data (G t) (MkG : (forall (x) (-> x (G (Box x))))))\n\
             (def f : (forall (t) (-> (G t) Int)) (fn (g) (match g ((MkG v) (+ v 1)))))"
        ),
        Err(pairs(&[(
            "type.mismatch",
            "f/body/fn-body/arm[0]/rhs/arg[0]"
        )]))
    );
}

#[test]
fn refined_pair_components_are_rigid_in_the_arm() {
    assert_eq!(
        run(&pair_eval("((PairE a b) (P (+ (eval a) 1) (eval b)))")),
        Err(pairs(&[(
            "type.mismatch",
            "eval/body/fn-body/arm[4]/rhs/arg[0]/arg[0]"
        )]))
    );
}

#[test]
fn refining_constructor_variables_take_equations_from_concrete_scrutinees() {
    assert_eq!(
        run(&format!(
            "{LIST}(data (E t) (ListE : (forall (a) (E (List a)))))\n\
             (def f : (-> (E (List Int)) (List Int)) (fn (e) (match e ((ListE) (Cons 1 (Nil))))))"
        )),
        Ok(pairs(&[("f", "(-> (E (List Int)) (List Int))")]))
    );
}

#[test]
fn the_pair_evaluator_checks() {
    assert_eq!(
        run(&pair_eval("((PairE a b) (P (eval a) (eval b)))")),
        Ok(pairs(&[("eval", "(forall (t) (-> (Expr t) t))")]))
    );
}

#[test]
fn nested_matches_on_refined_components_check() {
    assert_eq!(
        run(&format!(
            "{PAIR_EXPR}(def g : (forall (t) (-> (Expr t) Int)) (fn (e) (match e \
             ((PairE x y) (match x ((Lit n) n) (_ 0))) (_ 0))))"
        )),
        Ok(pairs(&[("g", "(forall (t) (-> (Expr t) Int))")]))
    );
}

#[test]
fn existential_types_are_not_first_order() {
    assert_eq!(
        run(&format!(
            "{SHOWABLE}(def bad (fn (s) (match s ((MkShowable x f) (show x)))))"
        )),
        Err(pairs(&[(
            "type.not_first_order",
            "bad/body/fn-body/arm[0]/rhs/arg[0]"
        )]))
    );
    assert_eq!(
        run(&format!(
            "{SHOWABLE}(def bad2 : (-> Showable Bool) (fn (s) (match s ((MkShowable x _) (eq x x)))))"
        )),
        Err(pairs(&[(
            "type.not_first_order",
            "bad2/body/fn-body/arm[0]/rhs/arg[0]"
        )]))
    );
}

#[test]
fn deferred_first_order_checks_see_equations_from_closed_arms() {
    assert_eq!(
        run(&format!(
            "{LIST}(data (E t) (FnE : (E (-> Int Int))))\n\
             (data (Ex u) (MkEx : (forall (a) (-> (List a) (E a) (Ex Int)))))\n\
             (def cmp : (forall (a) (-> a a Bool)) (fn (x y) (eq x y)))\n\
             (def bad : (-> (Ex Int) Bool) (fn (s) (match s ((MkEx x e) (match e ((FnE) (cmp x x)))))))"
        )),
        Err(pairs(&[(
            "type.not_first_order",
            "bad/body/fn-body/arm[0]/rhs/arm[0]/rhs/head"
        )]))
    );
}

#[test]
fn gadt_needs_annotation_hint_mentions_the() {
    let src = format!("{EXPR}(def ev (fn (e) (match e ((Lit n) n) (_ 0))))");
    let ds = check_program(&Env::new(), &parse_program(&src).unwrap()).unwrap_err();
    let hint = ds[0].hint.clone().unwrap_or_default();
    assert!(hint.contains("(the TYPE (match ...))"), "{hint}");
}

const G: &str = "(data (G t) (GZ : (G Int)) (GO : (G Bool)))\n";

#[test]
fn refining_patterns_cannot_type_case_on_an_unknown_type() {
    assert_eq!(
        run(&format!(
            "{G}(data (Opt a) (ONone) (OSome a))\n\
             (def coerce : (forall (a) (-> a (G Int) a)) (fn (x d) (match x ((GZ) d) (_ x))))\n\
             (def oops : (Opt Int) (coerce (ONone) (GZ)))"
        )),
        Err(pairs(&[(
            "type.mismatch",
            "coerce/body/fn-body/arm[0]/pat"
        )]))
    );
}

#[test]
fn nested_refining_patterns_cannot_refine_an_arm_skolem() {
    assert_eq!(
        run(&format!(
            "{LIST}{G}(data (T t) (TL : (forall (a) (-> a (T (List a))))))\n\
             (def f : (forall (t) (-> (T t) t)) (fn (e) (match e ((TL (GZ)) (Cons (GZ) (Nil))) \
             ((TL x) (Cons x (Nil))))))"
        )),
        Err(pairs(&[(
            "type.mismatch",
            "f/body/fn-body/arm[0]/pat/field[0]"
        )]))
    );
}

#[test]
fn refining_patterns_cannot_refine_an_existential() {
    assert_eq!(
        run(&format!(
            "{G}(data Any (MkAny : (forall (a) (-> a Any))))\n\
             (def h : (-> Any Int) (fn (v) (match v ((MkAny (GZ)) 1) (_ 0))))"
        )),
        Err(pairs(&[(
            "type.mismatch",
            "h/body/fn-body/arm[0]/pat/field[0]"
        )]))
    );
}

#[test]
fn equations_on_a_patterns_own_skolems_keep_outer_variables_bindable() {
    assert_eq!(
        run(&format!(
            "{LIST}(data (T t) (TL : (forall (a) (-> a (T (List a))))))\n\
             (def g : (-> (T (List Int)) Int) (fn (e) (let ((r (match e ((TL x) x)))) (+ r 1))))"
        )),
        Ok(pairs(&[("g", "(-> (T (List Int)) Int)")]))
    );
}

#[test]
fn equations_on_a_patterns_own_skolems_keep_the_match_result_bindable() {
    assert_eq!(
        run(
            "(data (Pr a b) (P a b))\n(data (Ex t) (Pa : (forall (a b) (-> a b (Ex (Pr a b))))))\n\
             (def k (fn (e) (match (the (Ex (Pr Int Int)) e) ((Pa x y) x))))"
        ),
        Ok(pairs(&[("k", "(-> (Ex (Pr Int Int)) Int)")]))
    );
}

fn checked(src: &str) -> Checked {
    check_program(&Env::new(), &parse_program(src).unwrap()).unwrap_or_else(|ds| panic!("{ds:?}"))
}

#[test]
fn first_order_requirements_flow_through_equality_proofs() {
    let c = checked(
        "(data (Eq a b) (Refl : (forall (x) (Eq x x))))\n\
         (def same : (forall (a b) (-> (Eq a b) a b Bool)) (fn (p x y) (match p ((Refl) (eq x y)))))",
    );
    let s = &c.defs[0].scheme;
    assert_eq!(
        type_text(&s.to_surface()),
        "(forall (a b) (-> (Eq a b) a b Bool))"
    );
    assert!(s.vars[0].first_order, "{s:?}");
}

const PR_EX: &str =
    "(data (Pr a b) (P a b))\n(data (Ex t) (Pa : (forall (a b) (-> a b (Ex (Pr a b))))))\n";

#[test]
fn first_order_requirements_before_a_match_flow_into_its_skolems() {
    // `eq v v` flags `t` first-order before the arm learns `t := (Pr a b)`.
    let c = checked(&format!(
        "{PR_EX}(def h : (forall (t) (-> (Ex t) t Bool)) (fn (e v) \
         (if (eq v v) (match e ((Pa x y) (eq x x))) false)))"
    ));
    assert_eq!(
        type_text(&c.defs[0].scheme.to_surface()),
        "(forall (t) (-> (Ex t) t Bool))"
    );
    // The same with the requirement after the match.
    checked(&format!(
        "{PR_EX}(def h : (forall (t) (-> (Ex t) t Bool)) (fn (e v) \
         (if (match e ((Pa x y) true)) (eq v v) false)))"
    ));
}

#[test]
fn forced_first_order_flags_end_with_their_equation() {
    // Inside the `(R)` arm, `t := (Pr a Int)` with `t` first-order makes the existential `a`
    // first-order. After that arm `q` may be `Elsewise`, so `a` may be a function again.
    assert_eq!(
        run(&format!(
            "{PR_EX}(data (Q a b) (R : (forall (x) (Q x (Pr x Int)))) (Elsewise : (forall (a b) (Q a b))))\n\
             (data (S t) (MkS : (forall (a t) (-> a (Q a t) (S t)))))\n\
             (def bad : (forall (t) (-> (S t) t Bool)) (fn (s v) (if (eq v v) \
             (match s ((MkS x q) (let ((k (the Int (match q ((R) 0) (_ 1))))) (eq x x)))) false)))"
        )),
        Err(pairs(&[(
            "type.not_first_order",
            "bad/body/fn-body/then/arm[0]/rhs/let-body/arg[0]"
        )]))
    );
}

#[test]
fn non_first_order_pattern_skolems_are_explained() {
    let src = format!("{SHOWABLE}(def bad (fn (s) (match s ((MkShowable x f) (show x)))))");
    let ds = check_program(&Env::new(), &parse_program(&src).unwrap()).unwrap_err();
    assert_eq!(ds[0].code, "type.not_first_order");
    assert_eq!(
        ds[0].message,
        "`a` is a type chosen where this value was constructed, so it may contain functions, \
         but a first-order type is required here"
    );
}

#[test]
fn a_gadt_match_gets_no_add_arms_repair() {
    // The witness may be an arm pattern typing rejects, so no fix adds it.
    let src = format!(
        "{EXPR}(def ei : (-> (Expr Int) Int) (fn (e) (match e ((Add x y) 0) ((If c a b) 0))))"
    );
    let ds = check_program(&Env::new(), &parse_program(&src).unwrap()).unwrap_err();
    assert_eq!(ds[0].code, "type.non_exhaustive");
    assert!(ds[0].repair.is_none(), "{:?}", ds[0].repair);
    // A plain type nested under nothing refining still gets one.
    let src = "(data (Opt a) (No) (Yes a))\n(def f (fn (o) (match o ((No) 0))))";
    let ds = check_program(&Env::new(), &parse_program(src).unwrap()).unwrap_err();
    assert!(
        matches!(ds[0].repair.as_deref(), Some(alang_syntax::Repair::AddArms(a)) if a == &["(Yes _)"]),
        "{:?}",
        ds[0].repair
    );
}
