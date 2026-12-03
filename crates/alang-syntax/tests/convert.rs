// Test helpers return `Diagnostic` by value, same as the library (see the allow in src/lib.rs).
#![allow(clippy::result_large_err)]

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

fn ex(src: &str) -> Result<Expr, Diagnostic> {
    expr_from(&read_all(src).unwrap()[0], &AstPath::root("e"))
}

fn var(n: &str) -> Expr {
    Expr::Var(n.into())
}

fn int(n: i64) -> Expr {
    Expr::Lit(Lit::Int(n))
}

#[test]
fn converts_core_expressions() {
    assert_eq!(
        ex("(f x 1)").unwrap(),
        Expr::App(Box::new(var("f")), vec![var("x"), int(1)])
    );
    assert_eq!(
        ex("(Cons 1 (Nil))").unwrap(),
        Expr::Ctor(
            "Cons".into(),
            vec![int(1), Expr::Ctor("Nil".into(), vec![])]
        )
    );
    assert_eq!(
        ex("(fn (x _) x)").unwrap(),
        Expr::Fn(vec!["x".into(), "_".into()], Box::new(var("x")))
    );
    assert_eq!(
        ex("(let ((x 1) (y x)) y)").unwrap(),
        Expr::Let(
            vec![("x".into(), int(1)), ("y".into(), var("x"))],
            Box::new(var("y"))
        )
    );
    assert_eq!(
        ex("(if true unit 2.5)").unwrap(),
        Expr::If(
            Box::new(Expr::Lit(Lit::Bool(true))),
            Box::new(Expr::Lit(Lit::Unit)),
            Box::new(Expr::Lit(Lit::Float(2.5)))
        )
    );
    assert_eq!(
        ex("((f) x)").unwrap(),
        Expr::App(
            Box::new(Expr::App(Box::new(var("f")), vec![])),
            vec![var("x")]
        )
    );
    assert_eq!(
        ex("(the Int (quote (splice q)))").unwrap(),
        Expr::The(
            Box::new(con("Int")),
            Box::new(Expr::Quote(Box::new(Expr::Splice(Box::new(var("q"))))))
        )
    );
}

#[test]
fn converts_match_and_patterns() {
    let e = ex("(match xs ((Nil) 0) ((Cons _ r) r) (#\\a 1) (\"s\" 2) (false 3) (y y))").unwrap();
    let Expr::Match(scrut, arms) = e else {
        panic!("expected a match")
    };
    assert_eq!(*scrut, var("xs"));
    let pats: Vec<Pattern> = arms.into_iter().map(|a| a.pat).collect();
    assert_eq!(
        pats,
        vec![
            Pattern::Ctor("Nil".into(), vec![]),
            Pattern::Ctor("Cons".into(), vec![Pattern::Wild, Pattern::Var("r".into())]),
            Pattern::Lit(Lit::Char('a')),
            Pattern::Lit(Lit::Str("s".into())),
            Pattern::Lit(Lit::Bool(false)),
            Pattern::Var("y".into()),
        ]
    );
}

#[test]
fn expression_errors_have_codes_and_paths() {
    let cases = [
        ("Nil", "parse.bare_constructor", "e"),
        ("()", "parse.empty_list", "e"),
        ("(f fn)", "parse.reserved_word", "e/arg[0]"),
        ("(fn (x) (match x))", "parse.bad_form", "e/fn-body"),
        ("(fn (X) 1)", "parse.bad_param", "e/param[0]"),
        ("(let () 1)", "parse.bad_form", "e"),
        ("(let ((x 1) (2 y)) x)", "parse.bad_form", "e/bind[1]"),
        (
            "(match x ((Some 1.5) 0))",
            "parse.float_pattern",
            "e/arm[0]/pat/field[0]",
        ),
        (
            "(match x (None 0))",
            "parse.bare_constructor",
            "e/arm[0]/pat",
        ),
        ("(match x (((f) y) 0))", "parse.bad_pattern", "e/arm[0]/pat"),
        (
            "(+ 1 4611686018427387904)",
            "parse.int_out_of_range",
            "e/arg[1]",
        ),
        ("(if c t)", "parse.bad_form", "e"),
        ("(the Int)", "parse.bad_form", "e"),
    ];
    for (src, code, path) in cases {
        let d = ex(src).unwrap_err();
        assert_eq!(
            (d.code.as_str(), d.path.as_deref()),
            (code, Some(path)),
            "for {src}"
        );
    }
}

#[test]
fn bare_constructor_error_suggests_fix() {
    assert_eq!(ex("Nil").unwrap_err().hint.as_deref(), Some("write (Nil)"));
}

#[test]
fn converts_toplevel_forms() {
    let forms = parse_program(
        "(data (List a) (Nil) (Cons a (List a)))\n\
         (data Color (Red) (Green))\n\
         (def id : (forall (a) (-> a a)) (fn (x) x))\n\
         (def one 1)",
    )
    .unwrap();
    assert_eq!(
        forms[0],
        TopLevel::Data(DataDecl {
            name: "List".into(),
            params: vec!["a".into()],
            options: DataOptions::default(),
            ctors: vec![
                CtorDecl::Plain {
                    name: "Nil".into(),
                    fields: vec![]
                },
                CtorDecl::Plain {
                    name: "Cons".into(),
                    fields: vec![tvar("a"), Type::Con("List".into(), vec![tvar("a")])],
                },
            ],
        })
    );
    assert_eq!(forms[1].name(), "Color");
    let TopLevel::Def(id) = &forms[2] else {
        panic!("expected a def")
    };
    assert!(matches!(id.ann, Some(Type::Forall(..))));
    assert_eq!(
        forms[3],
        TopLevel::Def(DefDecl {
            name: "one".into(),
            ann: None,
            body: int(1)
        })
    );
}

#[test]
fn converts_gadt_constructors() {
    let forms = parse_program("(data (Expr t) (Lit : (-> Int (Expr Int))))").unwrap();
    let TopLevel::Data(d) = &forms[0] else {
        panic!("expected data")
    };
    assert_eq!(
        d.ctors,
        vec![CtorDecl::Gadt {
            name: "Lit".into(),
            sig: Type::Fun(
                vec![con("Int")],
                Box::new(Type::Con("Expr".into(), vec![con("Int")]))
            ),
        }]
    );
}

#[test]
fn collects_all_toplevel_errors() {
    let errs = parse_program(
        "(def a Nil)\n(def b (None))\n(foo)\n(data (List A) (Nil))\n(def Bad 1)\n(data T (lower))",
    )
    .unwrap_err();
    let got: Vec<(&str, Option<&str>)> = errs
        .iter()
        .map(|d| (d.code.as_str(), d.path.as_deref()))
        .collect();
    assert_eq!(
        got,
        vec![
            ("parse.bare_constructor", Some("a/body")),
            ("parse.bad_toplevel", Some("form[2]")),
            ("parse.bad_type_var", Some("List/param[0]")),
            ("parse.bad_name", Some("form[4]")),
            ("parse.bad_data_option", Some("T/lower")),
        ]
    );
}

#[test]
fn reader_errors_surface_from_parse_program() {
    let errs = parse_program("(def a").unwrap_err();
    assert_eq!(errs[0].code, "parse.unexpected_eof");
}

#[test]
fn parse_expr_requires_exactly_one_form() {
    assert_eq!(
        parse_expr("(f 1)").unwrap(),
        Expr::App(Box::new(var("f")), vec![int(1)])
    );
    assert_eq!(
        parse_expr("1 2").unwrap_err().code,
        "parse.expected_one_expr"
    );
    assert_eq!(parse_expr("Nil").unwrap_err().path.as_deref(), Some("expr"));
}

#[test]
fn malformed_def_annotation_is_bad_form_at_name() {
    for src in ["(def x :)", "(def x : Int)"] {
        let d = &parse_program(src).unwrap_err()[0];
        assert_eq!(
            (d.code.as_str(), d.path.as_deref()),
            ("parse.bad_form", Some("x")),
            "{src}"
        );
    }
}

#[test]
fn malformed_gadt_ctor_is_bad_ctor() {
    for src in ["(data T (Lit :))", "(data T (Lit : A B))"] {
        let d = &parse_program(src).unwrap_err()[0];
        assert_eq!(
            (d.code.as_str(), d.path.as_deref()),
            ("parse.bad_ctor", Some("T/ctor[0]")),
            "{src}"
        );
    }
}

#[test]
fn let_allows_underscore_binder() {
    assert_eq!(
        ex("(let ((_ (print 1))) 2)").unwrap(),
        Expr::Let(
            vec![(
                "_".to_string(),
                Expr::App(Box::new(var("print")), vec![int(1)])
            )],
            Box::new(int(2))
        )
    );
}

#[test]
fn parse_type_requires_exactly_one_form() {
    assert_eq!(
        parse_type("(-> Int a)").unwrap(),
        Type::Fun(vec![con("Int")], Box::new(tvar("a")))
    );
    assert_eq!(
        parse_type("Int Int").unwrap_err().code,
        "parse.expected_one_type"
    );
    assert_eq!(parse_type("").unwrap_err().code, "parse.expected_one_type");
    let d = parse_type("(Int").unwrap_err();
    assert_eq!(d.code, "parse.unexpected_eof");
    let d = parse_type("(forall () Int)").unwrap_err();
    assert_eq!(d.path.as_deref().map(|p| p.starts_with("type")), Some(true));
}

#[test]
fn is_type_var_is_public() {
    assert!(is_type_var("a"));
    assert!(!is_type_var("A"));
    assert!(!is_type_var("fn"));
}

fn let_of(n: usize) -> String {
    let binds: String = (0..n).map(|i| format!("(a{i} {i})")).collect();
    format!("(def big (let ({binds}) a0))")
}

fn first_code(src: &str) -> String {
    parse_program(src).unwrap_err()[0].code.clone()
}

/// A `let` with N bindings desugars to N nested lets, so a wide one is as deep as a deeply
/// nested one, and is rejected like one.
#[test]
fn wide_lets_fns_and_applications_count_as_nesting() {
    assert_eq!(first_code(&let_of(4100)), "parse.too_deep");
    let d = &parse_program(&let_of(4100)).unwrap_err()[0];
    assert!(d.message.contains("desugared"), "{d:?}");
    assert!(d.hint.as_deref().unwrap().contains("1024"), "{d:?}");
    let params: String = (0..4100).map(|i| format!("p{i} ")).collect();
    assert_eq!(
        first_code(&format!("(def f (fn ({params}) 1))")),
        "parse.too_deep"
    );
    let args: String = (0..4100).map(|i| format!("{i} ")).collect();
    assert_eq!(first_code(&format!("(def f (g {args}))")), "parse.too_deep");
    // Nesting adds up across forms: 600 nested `fn`s of two parameters each.
    let nested = format!("{}1{}", "(fn (a b) ".repeat(600), ")".repeat(600));
    assert_eq!(first_code(&format!("(def f {nested})")), "parse.too_deep");
}

/// A huge `let` is rejected quickly, without converting (or recursing into) all of it.
#[test]
fn huge_lets_are_rejected_quickly() {
    let src = let_of(250_000);
    let start = std::time::Instant::now();
    assert_eq!(first_code(&src), "parse.too_deep");
    assert!(start.elapsed().as_secs() < 5, "{:?}", start.elapsed());
}

#[test]
fn normal_programs_are_within_the_limits() {
    parse_program(&let_of(500)).unwrap();
    let params: String = (0..500).map(|i| format!("p{i} ")).collect();
    parse_program(&format!("(def f (fn ({params}) 1))")).unwrap();
    let nested = format!("{}1{}", "(fn (a b) ".repeat(300), ")".repeat(300));
    parse_program(&format!("(def f {nested})")).unwrap();
}

fn match_of(n: usize) -> String {
    let arms: String = (0..n).map(|i| format!("({i} {i})")).collect();
    format!("(def m (fn (x) (match x {arms})))")
}

fn data_of(n: usize) -> String {
    let ctors: String = (0..n).map(|i| format!("(C{i})")).collect();
    format!("(data Big {ctors})")
}

#[test]
fn matches_and_data_types_have_a_maximum_width() {
    parse_program(&match_of(1024)).unwrap();
    let d = &parse_program(&match_of(1025)).unwrap_err()[0];
    assert_eq!(d.code, "parse.too_large");
    assert!(d.message.contains("1025 arms"), "{d:?}");
    assert!(d.hint.as_deref().unwrap().contains("1024"), "{d:?}");
    parse_program(&data_of(1024)).unwrap();
    let d = &parse_program(&data_of(1025)).unwrap_err()[0];
    assert_eq!(d.code, "parse.too_large");
    assert!(d.message.contains("1025 constructors"), "{d:?}");
}

#[test]
fn data_options_come_before_the_constructors() {
    let t = parse_program(
        "(data (Map k v) (canonical-via map-to-list) (opaque) (generate-via map-from-list) (MapLeaf) (MapNode Int k v (Map k v) (Map k v)))",
    )
    .unwrap();
    let TopLevel::Data(d) = &t[0] else { panic!() };
    assert_eq!(
        d.options,
        DataOptions {
            opaque: true,
            generate_via: Some("map-from-list".into()),
            canonical_via: Some("map-to-list".into()),
        }
    );
    assert_eq!(d.ctors.len(), 2);
    // Printed in a fixed order: opaque, generate-via, canonical-via.
    assert_eq!(
        t[0].to_sexpr().to_string(),
        "(data (Map k v) (opaque) (generate-via map-from-list) (canonical-via map-to-list) (MapLeaf) (MapNode Int k v (Map k v) (Map k v)))"
    );
}

#[test]
fn bad_data_options_are_refused() {
    for (src, path) in [
        ("(data T (opaque) (opaque) (A))", "T/opaque"),
        ("(data T (A) (opaque))", "T/opaque"),
        ("(data T (sealed) (A))", "T/sealed"),
        ("(data T (generate-via) (A))", "T/generate-via"),
        ("(data T (generate-via f g) (A))", "T/generate-via"),
        ("(data T (canonical-via Foo) (A))", "T/canonical-via"),
        ("(data T (opaque x) (A))", "T/opaque"),
    ] {
        let d = &parse_program(src).unwrap_err()[0];
        assert_eq!(d.code, "parse.bad_data_option", "{src}");
        assert_eq!(d.path.as_deref(), Some(path), "{src}");
        assert!(d.hint.is_some(), "{src}");
    }
}

/// A reader error in one expression or type (with any directives) gives its line and column
/// but names no top-level form; a source of forms still does (F2 Task 17).
#[test]
fn a_reader_error_in_one_expression_names_no_form() {
    let msgs = [
        parse_eval("(+ 1").unwrap_err().message,
        parse_eval("(use geo)\n(+ 1").unwrap_err().message,
        parse_eval(")").unwrap_err().message,
        parse_expr("(f 1x)").unwrap_err().message,
        parse_type("(-> Int").unwrap_err().message,
    ];
    for m in &msgs {
        assert!(!m.contains("top-level form"), "{m}");
        assert!(m.contains("line ") && m.contains("column "), "{m}");
    }
    assert!(msgs[0].ends_with("(line 1, column 1)"), "{}", msgs[0]);
    assert!(msgs[1].ends_with("(line 2, column 1)"), "{}", msgs[1]);
    let e = parse_batch("(def a 1)\n(def b (+ 1 2)\n").unwrap_err();
    assert!(
        e[0].message
            .ends_with("(in top-level form 2, line 2, column 1)"),
        "{}",
        e[0].message
    );
}
