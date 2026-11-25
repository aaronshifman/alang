use alang_syntax::{DataDecl, TopLevel, parse_program};
use alang_types::*;

fn decls(src: &str) -> Vec<DataDecl> {
    parse_program(src)
        .unwrap()
        .into_iter()
        .map(|t| match t {
            TopLevel::Data(d) => d,
            TopLevel::Def(_) | TopLevel::Effect(_) => panic!("only data in these tests"),
        })
        .collect()
}

fn check(src: &str) -> (Env, Vec<alang_syntax::Diagnostic>) {
    let mut env = Env::new();
    let errs = check_data_batch(&mut env, &decls(src));
    (env, errs)
}

fn ctor_type(env: &Env, name: &str) -> String {
    type_text(&env.ctor(name).unwrap().scheme.to_surface())
}

#[test]
fn builds_constructor_schemes() {
    let (env, errs) = check("(data (List a) (Nil) (Cons a (List a)))");
    assert!(errs.is_empty(), "{errs:?}");
    assert_eq!(ctor_type(&env, "Nil"), "(forall (a) (List a))");
    assert_eq!(
        ctor_type(&env, "Cons"),
        "(forall (a) (-> a (List a) (List a)))"
    );
    let cons = env.ctor("Cons").unwrap();
    assert_eq!((cons.type_name.as_str(), cons.index), ("List", 1));
    assert_eq!(
        cons.fields,
        vec![Ty::Gen(0), Ty::app("List", vec![Ty::Gen(0)])]
    );
    assert!(env.data("List").unwrap().first_order);
}

#[test]
fn monomorphic_types_have_unquantified_schemes() {
    let (env, errs) = check("(data Color (Red) (Green) (Rgb Int Int Int))");
    assert!(errs.is_empty(), "{errs:?}");
    assert_eq!(ctor_type(&env, "Red"), "Color");
    assert_eq!(ctor_type(&env, "Rgb"), "(-> Int Int Int Color)");
}

#[test]
fn mutually_recursive_declarations_in_one_batch() {
    let (env, errs) =
        check("(data Tree (Node Int Forest))\n(data Forest (FNil) (FCons Tree Forest))");
    assert!(errs.is_empty(), "{errs:?}");
    assert_eq!(ctor_type(&env, "Node"), "(-> Int Forest Tree)");
}

#[test]
fn first_order_is_a_fixpoint_over_fields() {
    let (env, errs) = check(
        "(data Fun (Wrap (-> Int Int)))\n\
         (data Holder (H Fun))\n\
         (data (Box a) (B a))\n\
         (data Loop (L Loop Int))\n\
         (data Bad1 (X Bad2))\n\
         (data Bad2 (Y Bad1) (Z (-> Unit Unit)))",
    );
    assert!(errs.is_empty(), "{errs:?}");
    let fo = |n: &str| env.data(n).unwrap().first_order;
    assert!(!fo("Fun"));
    assert!(!fo("Holder"));
    assert!(fo("Box"));
    assert!(fo("Loop"));
    assert!(!fo("Bad1"));
    assert!(!fo("Bad2"));
    assert!(!env.con_first_order("Fun"));
    assert!(env.con_first_order("Int"));
}

#[test]
fn data_errors_have_codes_and_paths() {
    let cases = [
        ("(data Int (I))", "resolve.duplicate_type", "Int"),
        ("(data T (A))\n(data T (B))", "resolve.duplicate_type", "T"),
        (
            "(data (T a a) (A))",
            "resolve.duplicate_type_var",
            "T/param[1]",
        ),
        ("(data T (A) (A))", "resolve.duplicate_ctor", "T/ctor[1]"),
        (
            "(data T (A))\n(data U (A))",
            "resolve.duplicate_ctor",
            "U/ctor[0]",
        ),
        (
            "(data T (A Strin))",
            "resolve.unknown_type",
            "T/ctor[0]/field[0]",
        ),
        (
            "(data T (A (Array Int Int)))",
            "type.kind_mismatch",
            "T/ctor[0]/field[0]",
        ),
        (
            "(data T (A b))",
            "type.unbound_type_var",
            "T/ctor[0]/field[0]",
        ),
        (
            "(data (T a) (A (forall (b) b)))",
            "type.higher_rank",
            "T/ctor[0]/field[0]",
        ),
        (
            "(data (E t) (Lit : (-> Int Int)))",
            "type.gadt_bad_result",
            "E/ctor[0]/sig",
        ),
        (
            "(data (E t) (Lit : (-> Int (E Int Int))))",
            "type.kind_mismatch",
            "E/ctor[0]/sig/result",
        ),
        (
            "(data (E t) (Lit : (-> t (E Int))))",
            "type.unbound_type_var",
            "E/ctor[0]/sig/arg[0]",
        ),
    ];
    for (src, code, path) in cases {
        let (_, errs) = check(src);
        let got: Vec<_> = errs
            .iter()
            .map(|d| (d.code.as_str(), d.path.as_deref()))
            .collect();
        assert_eq!(got, vec![(code, Some(path))], "for {src}");
    }
}

#[test]
fn constructors_are_unique_across_batches() {
    let mut env = Env::new();
    assert!(check_data_batch(&mut env, &decls("(data T (A))")).is_empty());
    let errs = check_data_batch(&mut env, &decls("(data U (A))"));
    assert_eq!(errs[0].code, "resolve.duplicate_ctor");
}

#[test]
fn unknown_field_type_suggests() {
    let (_, errs) = check("(data T (A Strin))");
    assert_eq!(errs[0].hint.as_deref(), Some("did you mean `String`?"));
}

const EXPR: &str = "(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))) \
                    (Add : (-> (Expr Int) (Expr Int) (Expr Int))) \
                    (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))))";

#[test]
fn gadt_constructors_have_their_own_schemes() {
    let (env, errs) = check(EXPR);
    assert!(errs.is_empty(), "{errs:?}");
    assert_eq!(ctor_type(&env, "Lit"), "(-> Int (Expr Int))");
    assert_eq!(
        ctor_type(&env, "If"),
        "(forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))"
    );
    let lit = env.ctor("Lit").unwrap();
    assert_eq!(lit.result, vec![Ty::int()]);
    assert_eq!(lit.fields, vec![Ty::int()]);
    assert!(lit.refines());
    assert!(!env.ctor("If").unwrap().refines());
    assert!(env.data("Expr").unwrap().first_order);
}

#[test]
fn ordinary_constructors_have_parameter_results() {
    let (env, _) =
        check("(data (Two a b) (Two a b))\n(data (Box a) (B : (forall (x) (-> x (Box x)))))");
    let p = env.ctor("Two").unwrap();
    assert_eq!(p.result, vec![Ty::Gen(0), Ty::Gen(1)]);
    assert!(!p.refines());
    assert!(!env.ctor("B").unwrap().refines());
}

#[test]
fn existential_constructors() {
    let (env, errs) =
        check("(data Showable (MkShowable : (forall (a) (-> a (-> a String) Showable))))");
    assert!(errs.is_empty(), "{errs:?}");
    let c = env.ctor("MkShowable").unwrap();
    assert_eq!(c.existentials(), vec![true]);
    assert!(!c.refines());
    assert!(!env.data("Showable").unwrap().first_order);
    let (env, _) = check(EXPR);
    assert_eq!(env.ctor("If").unwrap().existentials(), vec![false]);
}

#[test]
fn repeated_result_variables_refine_and_permutations_do_not() {
    let (env, errs) =
        check("(data (Pa x y) (P : (forall (a) (Pa a a))) (Q : (forall (a b) (Pa b a))))");
    assert!(errs.is_empty(), "{errs:?}");
    assert!(env.ctor("P").unwrap().refines());
    assert!(!env.ctor("Q").unwrap().refines());
}
