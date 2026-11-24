use alang_syntax::{parse_expr, parse_program};
use alang_types::{Env, Sizes, Ty, check_expr_at, check_program, generatable, property_params};

fn env(src: &str) -> Env {
    check_program(&Env::new(), &parse_program(src).unwrap())
        .unwrap()
        .env
}

fn list(t: Ty) -> Ty {
    Ty::app("List", vec![t])
}

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))";

#[test]
fn property_parameters() {
    let t = Ty::fun_n(vec![Ty::int(), Ty::string()], Ty::bool());
    assert_eq!(
        property_params(&t, false),
        Some(vec![Ty::int(), Ty::string()])
    );
    let with_self = Ty::fun(
        Ty::fun(Ty::int(), Ty::int()),
        Ty::fun(Ty::int(), Ty::bool()),
    );
    assert_eq!(property_params(&with_self, true), Some(vec![Ty::int()]));
    assert_eq!(property_params(&Ty::bool(), false), Some(vec![]));
    assert_eq!(property_params(&Ty::fun(Ty::int(), Ty::int()), false), None);
    assert_eq!(property_params(&Ty::bool(), true), None);
}

#[test]
fn check_expr_at_roots_paths() {
    let ds =
        check_expr_at(&Env::new(), &parse_expr("(+ 1 true)").unwrap(), "law/body").unwrap_err();
    let path = ds[0].path.as_deref().unwrap();
    assert!(path.starts_with("law/body"), "{path}");
}

#[test]
fn generatable_types() {
    let e = env(&format!(
        "{LIST}\n(data Inf (More Inf))\n(data (Wrap a) (MkWrap (-> a a)))\n(data Void)\n\
         (data (Tree a) (Leaf a) (Node (Tree a) (Tree a)))\n\
         (data (Rose a) (Rose a (List (Rose a))))\n\
         (data A (A1 B))\n(data B (B1 A) (B2))\n\
         (data (Ph a) (MkPh))\n(data P (MkP (Ph P)))\n\
         (data R (MkR Int (Array R)))\n(data (Nest a) (NN) (N a (Nest (List a))))\n(data (Box a) (MkBox (Array a)))\n\
         (data (E t) (Lit : (-> Int (E Int))) (Not : (-> (E Bool) (E Bool))))"
    ));
    let ok = |t: Ty| assert_eq!(generatable(&e, std::slice::from_ref(&t)), Ok(()), "{t:?}");
    ok(list(Ty::int()));
    ok(Ty::app("Array", vec![list(Ty::string())]));
    ok(Ty::app("Tree", vec![Ty::app("Tree", vec![Ty::int()])]));
    ok(Ty::app("Rose", vec![Ty::int()]));
    ok(Ty::con("A"));
    ok(Ty::con("P"));
    ok(Ty::app("E", vec![Ty::int()]));
    let why = |t: Ty| generatable(&e, &[t]).unwrap_err().1;
    assert!(why(Ty::con("Inf")).contains("every constructor"));
    assert!(why(Ty::app("Wrap", vec![Ty::int()])).contains("functions"));
    assert!(why(Ty::fun(Ty::int(), Ty::int())).contains("functions"));
    assert!(why(Ty::app("Ref", vec![Ty::int()])).contains("Ref"));
    assert!(why(Ty::con("Void")).contains("no constructors"));
    // `Nil` is still a value: only constructors with generatable fields are used.
    ok(list(Ty::fun(Ty::int(), Ty::int())));
    // `(E Bool)` can only be built from another `(E Bool)`.
    assert!(why(Ty::app("E", vec![Ty::bool()])).starts_with("every constructor of `E`"));
    ok(Ty::con("R"));
    ok(Ty::app("Array", vec![Ty::fun(Ty::int(), Ty::int())])); // only (array)
    ok(Ty::app("Box", vec![Ty::fun(Ty::int(), Ty::int())])); // MkBox (array)
    ok(Ty::app("Nest", vec![Ty::int()])); // through NN
}

#[test]
fn sizes_pick_base_and_usable_constructors() {
    let e = env(&format!(
        "{LIST}\n(data (Tree a) (Node (Tree a) (Tree a)) (Leaf a))\n(data R (MkR Int (Array R)))"
    ));
    let roots = [
        list(Ty::int()),
        Ty::app("Tree", vec![Ty::bool()]),
        list(Ty::fun(Ty::int(), Ty::int())),
        Ty::con("R"),
    ];
    let s = Sizes::new(&e, &roots);
    let (c, fields) = s.base(&list(Ty::int())).unwrap();
    assert_eq!((c.name.as_str(), fields.len()), ("Nil", 0));
    let (c, fields) = s.base(&Ty::app("Tree", vec![Ty::bool()])).unwrap();
    assert_eq!((c.name.as_str(), fields), ("Leaf", vec![Ty::bool()]));
    let names =
        |t: &Ty| -> Vec<String> { s.usable(t).iter().map(|(c, _)| c.name.clone()).collect() };
    assert_eq!(names(&list(Ty::int())), ["Nil", "Cons"]);
    // A list of functions: only Nil (Cons would need a function).
    assert_eq!(names(&list(Ty::fun(Ty::int(), Ty::int()))), ["Nil"]);
    assert_eq!(s.height(&Ty::con("R")), Some(1));
    assert!(!s.finite(&Ty::fun(Ty::int(), Ty::int())));
}

#[test]
fn mutually_recursive_types_are_fast() {
    // Ten mutually recursive types, each with a base constructor and one constructor per other
    // type: the shape that made a path search factorial.
    let m = 10;
    let mut src = String::new();
    for i in 0..m {
        src.push_str(&format!("(data T{i} (B{i})"));
        for j in 0..m {
            if j != i {
                src.push_str(&format!(" (C{i}x{j} T{j})"));
            }
        }
        src.push_str(")\n");
    }
    let e = env(&src);
    let start = std::time::Instant::now();
    assert_eq!(generatable(&e, &[Ty::con("T0")]), Ok(()));
    assert!(
        start.elapsed() < std::time::Duration::from_millis(500),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn parameters_are_checked_together() {
    let e = env(&format!(
        "{LIST}\n(data (Tree a) (Leaf a) (Node (Tree a) (Tree a)))\n\
         (data (W a b c) (WN) (WA (W (List a) b c)) (WB (W a (List b) c)) (WC (W a b (List c))))"
    ));
    let roots = [
        Ty::app("W", vec![Ty::int(), Ty::int(), Ty::int()]),
        Ty::app("Tree", vec![Ty::int()]),
    ];
    let sizes = Sizes::new(&e, &roots);
    assert_eq!(
        generatable(&e, &roots).is_ok(),
        roots.iter().all(|r| sizes.finite(r))
    );
    let bad = [Ty::int(), Ty::fun(Ty::int(), Ty::int())];
    assert_eq!(generatable(&e, &bad).unwrap_err().0, 1);
}
