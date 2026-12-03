//! Spec §8: `print(parse(s)) == s`, checked from the AST side: for every valid AST,
//! `parse(print(ast)) == ast` and printing again yields identical text.

use alang_syntax::*;
use proptest::prelude::*;

fn valid_name(s: &str) -> bool {
    is_valid_symbol(s) && !KEYWORDS.contains(&s)
}

/// Value-variable names: valid symbols, not keywords, not starting with an uppercase letter.
fn var_name() -> impl Strategy<Value = String> {
    prop_oneof![
        4 => "[a-z][a-z0-9?!_-]{0,5}",
        1 => prop::sample::select(vec!["+", "-", "*", "eq?", "<=", "x1", "λ", "a.b", "->x"]).prop_map(String::from),
        1 => prop::collection::vec(prop::char::range('!', '~'), 1..5)
            .prop_map(|cs| cs.into_iter().collect::<String>()),
    ]
    .prop_filter("valid var name", |s| {
        valid_name(s) && !is_ctor_name(s) && is_var_name(s)
    })
}

/// Constructor and type-constructor names: start with an ASCII uppercase letter.
fn ctor_name() -> impl Strategy<Value = String> {
    "[A-Z][A-Za-z0-9?!_-]{0,5}".prop_filter("valid ctor name", |s| valid_name(s) && is_ctor_name(s))
}

/// Type variables: start with an ASCII lowercase letter, not a keyword.
fn tvar_name() -> impl Strategy<Value = String> {
    "[a-z][a-z0-9_]{0,3}".prop_filter("valid type var", |s| valid_name(s) && is_type_var(s))
}

fn binder() -> impl Strategy<Value = String> {
    prop_oneof![4 => var_name(), 1 => Just("_".to_string())]
}

fn lit() -> impl Strategy<Value = Lit> {
    prop_oneof![
        prop_oneof![
            Just(INT_MIN),
            Just(INT_MAX),
            Just(0),
            Just(-1),
            INT_MIN..=INT_MAX
        ]
        .prop_map(Lit::Int),
        any::<f64>()
            .prop_filter("finite", |x| x.is_finite())
            .prop_map(Lit::Float),
        any::<String>().prop_map(Lit::Str),
        any::<char>().prop_map(Lit::Char),
        prop::collection::vec(any::<u8>(), 0..8).prop_map(Lit::Bytes),
        any::<bool>().prop_map(Lit::Bool),
        Just(Lit::Unit),
    ]
}

fn ty() -> impl Strategy<Value = Type> {
    let leaf = prop_oneof![
        tvar_name().prop_map(Type::Var),
        ctor_name().prop_map(|n| Type::Con(n, vec![])),
    ];
    leaf.prop_recursive(3, 24, 3, |inner| {
        prop_oneof![
            (ctor_name(), prop::collection::vec(inner.clone(), 1..3))
                .prop_map(|(n, args)| Type::Con(n, args)),
            (prop::collection::vec(inner.clone(), 0..3), inner.clone())
                .prop_map(|(args, res)| Type::Fun(args, Box::new(res))),
            (prop::collection::vec(tvar_name(), 1..3), inner)
                .prop_map(|(vs, body)| Type::Forall(vs, Box::new(body))),
        ]
    })
}

fn pattern() -> impl Strategy<Value = Pattern> {
    let leaf = prop_oneof![
        Just(Pattern::Wild),
        var_name().prop_map(Pattern::Var),
        // No float patterns.
        prop_oneof![
            prop_oneof![Just(INT_MIN), Just(INT_MAX), INT_MIN..=INT_MAX].prop_map(Lit::Int),
            any::<String>().prop_map(Lit::Str),
            any::<char>().prop_map(Lit::Char),
            any::<bool>().prop_map(Lit::Bool),
            Just(Lit::Unit),
        ]
        .prop_map(Pattern::Lit),
    ];
    leaf.prop_recursive(3, 16, 3, |inner| {
        (ctor_name(), prop::collection::vec(inner, 0..3)).prop_map(|(n, ps)| Pattern::Ctor(n, ps))
    })
}

/// A typed hole (TH1), `?` or `?name`; `expr` numbers them.
fn hole() -> impl Strategy<Value = Hole> {
    proptest::option::of("[a-z][a-z0-9_]{0,4}".prop_filter("hole name", |s| is_var_name(s)))
        .prop_map(|name| Hole { name, index: 0 })
}

/// Expressions, holes numbered in pre-order as `expr_from` numbers them.
fn expr() -> impl Strategy<Value = Expr> {
    let leaf = prop_oneof![
        4 => lit().prop_map(Expr::Lit),
        4 => var_name().prop_map(Expr::Var),
        1 => hole().prop_map(Expr::Hole),
    ];
    leaf.prop_recursive(4, 48, 3, |inner| {
        let bx = |e: Expr| Box::new(e);
        prop_oneof![
            (ctor_name(), prop::collection::vec(inner.clone(), 0..3))
                .prop_map(|(n, args)| Expr::Ctor(n, args)),
            (inner.clone(), prop::collection::vec(inner.clone(), 0..3))
                .prop_map(|(f, args)| Expr::App(Box::new(f), args)),
            (prop::collection::vec(binder(), 0..3), inner.clone())
                .prop_map(|(ps, b)| Expr::Fn(ps, Box::new(b))),
            (
                prop::collection::vec((binder(), inner.clone()), 1..3),
                inner.clone()
            )
                .prop_map(|(bs, b)| Expr::Let(bs, Box::new(b))),
            (inner.clone(), inner.clone(), inner.clone()).prop_map(move |(c, t, e)| Expr::If(
                bx(c),
                bx(t),
                bx(e)
            )),
            (
                inner.clone(),
                prop::collection::vec(
                    (pattern(), inner.clone()).prop_map(|(pat, rhs)| Arm { pat, rhs }),
                    1..3
                )
            )
                .prop_map(|(s, arms)| Expr::Match(Box::new(s), arms)),
            (ty(), inner.clone()).prop_map(|(t, e)| Expr::The(Box::new(t), Box::new(e))),
            inner.clone().prop_map(|e| Expr::Quote(Box::new(e))),
            inner.prop_map(|e| Expr::Splice(Box::new(e))),
        ]
    })
    .prop_map(|mut e| {
        number_holes(&mut e);
        e
    })
}

fn ctor_decl() -> impl Strategy<Value = CtorDecl> {
    prop_oneof![
        (ctor_name(), prop::collection::vec(ty(), 0..3))
            .prop_map(|(name, fields)| CtorDecl::Plain { name, fields }),
        (ctor_name(), ty()).prop_map(|(name, sig)| CtorDecl::Gadt { name, sig }),
    ]
}

fn toplevel() -> impl Strategy<Value = TopLevel> {
    prop_oneof![
        (var_name(), proptest::option::of(ty()), expr())
            .prop_map(|(name, ann, body)| TopLevel::Def(DefDecl { name, ann, body })),
        (
            ctor_name(),
            prop::collection::vec(tvar_name(), 0..3),
            any::<bool>(),
            proptest::option::of(var_name()),
            proptest::option::of(var_name()),
            prop::collection::vec(ctor_decl(), 0..3)
        )
            .prop_map(
                |(name, params, opaque, generate_via, canonical_via, ctors)| {
                    TopLevel::Data(DataDecl {
                        name,
                        params,
                        options: DataOptions {
                            opaque,
                            generate_via,
                            canonical_via,
                        },
                        ctors,
                    })
                }
            ),
    ]
}

proptest! {
    #[test]
    fn holes_are_numbered_one_to_n(e in expr()) {
        let indices: Vec<u32> = holes_in(&e).iter().map(|h| h.index).collect();
        let want: Vec<u32> = (1..=indices.len() as u32).collect();
        prop_assert_eq!(indices, want);
    }

    #[test]
    fn hole_spans_match_the_parsed_holes(e in expr()) {
        let printed = e.to_sexpr().to_string();
        let parsed = parse_expr(&printed).unwrap();
        let from_ast: Vec<String> = holes_in(&parsed)
            .iter()
            .map(|h| match &h.name {
                Some(n) => format!("?{n}"),
                None => "?".to_string(),
            })
            .collect();
        let from_text: Vec<String> = hole_spans(&printed)
            .unwrap()
            .iter()
            .map(|s| printed[s.start..s.end].to_string())
            .collect();
        prop_assert_eq!(from_ast, from_text);
    }

    #[test]
    fn program_round_trips(ast in prop::collection::vec(toplevel(), 0..4)) {
        let text = print_program(&ast);
        let reparsed = parse_program(&text)
            .map_err(|e| TestCaseError::fail(format!("{e:?}\n{text}")))?;
        prop_assert_eq!(&reparsed, &ast, "text: {}", text);
        prop_assert_eq!(print_program(&reparsed), text);
    }

    #[test]
    fn expr_round_trips(e in expr()) {
        let text = e.to_sexpr().to_string();
        let reparsed = parse_expr(&text)
            .map_err(|d| TestCaseError::fail(format!("{d:?}\n{text}")))?;
        prop_assert_eq!(&reparsed, &e, "text: {}", text);
        prop_assert_eq!(reparsed.to_sexpr().to_string(), text);
    }

    #[test]
    fn type_round_trips(t in ty()) {
        let text = t.to_sexpr().to_string();
        let reparsed = parse_type(&text)
            .map_err(|d| TestCaseError::fail(format!("{d:?}\n{text}")))?;
        prop_assert_eq!(&reparsed, &t, "text: {}", text);
        prop_assert_eq!(reparsed.to_sexpr().to_string(), text);
    }
}
