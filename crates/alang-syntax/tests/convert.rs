use alang_syntax::*;

fn ty(src: &str) -> Result<Type, Diagnostic> {
    type_from(&read_all(src).unwrap()[0], &AstPath::root("t"))
}

fn con(n: &str) -> Type {
    Type::Con(n.into(), vec![])
}

fn tvar(n: &str) -> Type {
    Type::Var(n.into())
}

#[test]
fn converts_types() {
    assert_eq!(ty("Int").unwrap(), con("Int"));
    assert_eq!(
        ty("(List a)").unwrap(),
        Type::Con("List".into(), vec![tvar("a")])
    );
    assert_eq!(
        ty("(-> Int Bool)").unwrap(),
        Type::Fun(vec![con("Int")], Box::new(con("Bool")))
    );
    assert_eq!(
        ty("(-> Unit)").unwrap(),
        Type::Fun(vec![], Box::new(con("Unit")))
    );
    assert_eq!(
        ty("(forall (a) (-> a a))").unwrap(),
        Type::Forall(
            vec!["a".into()],
            Box::new(Type::Fun(vec![tvar("a")], Box::new(tvar("a"))))
        )
    );
}

#[test]
fn type_errors_have_codes_and_paths() {
    let cases = [
        ("(-> Int (List))", "parse.bad_type", "t/result"),
        ("(->)", "parse.bad_form", "t"),
        ("(forall (A) A)", "parse.bad_type_var", "t/var[0]"),
        ("(forall () Int)", "parse.bad_form", "t"),
        ("(Map Int 7)", "parse.bad_type", "t/arg[1]"),
        ("42", "parse.bad_type", "t"),
    ];
    for (src, code, path) in cases {
        let d = ty(src).unwrap_err();
        assert_eq!(
            (d.code.as_str(), d.path.as_deref()),
            (code, Some(path)),
            "for {src}"
        );
    }
}
