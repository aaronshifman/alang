use alang_syntax::{parse_expr, parse_program};
use alang_types::{Env, Ty, check_expr_at, check_program, generatable, property_params};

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
fn generatable_types() {
    let e = env(&format!(
        "{LIST}\n(data Inf (More Inf))\n(data (Wrap a) (MkWrap (-> a a)))\n(data Void)"
    ));
    assert_eq!(generatable(&e, &list(Ty::int())), Ok(()));
    assert_eq!(
        generatable(&e, &Ty::app("Array", vec![list(Ty::string())])),
        Ok(())
    );
    let why = |t: Ty| generatable(&e, &t).unwrap_err();
    assert!(why(Ty::con("Inf")).contains("every constructor"));
    assert!(why(Ty::app("Wrap", vec![Ty::int()])).contains("functions"));
    assert!(why(Ty::fun(Ty::int(), Ty::int())).contains("functions"));
    assert!(why(Ty::app("Ref", vec![Ty::int()])).contains("Ref"));
    assert!(why(Ty::con("Void")).contains("no constructors"));
}

#[test]
fn check_expr_at_roots_paths() {
    let ds =
        check_expr_at(&Env::new(), &parse_expr("(+ 1 true)").unwrap(), "law/body").unwrap_err();
    let path = ds[0].path.as_deref().unwrap();
    assert!(path.starts_with("law/body"), "{path}");
}
