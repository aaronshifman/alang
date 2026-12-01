// Test helpers return `Diagnostic` by value, same as the library (see the allow in src/lib.rs).
#![allow(clippy::result_large_err)]

use alang_syntax::*;

fn ex(src: &str) -> Result<Expr, Diagnostic> {
    expr_from(&read_all(src).unwrap()[0], &AstPath::root("e"))
}

fn err(src: &str) -> (String, Option<String>) {
    let d = ex(src).unwrap_err();
    (d.code, d.path)
}

fn v(n: &str) -> Expr {
    Expr::Var(n.into())
}

fn int(n: i64) -> Expr {
    Expr::Lit(Lit::Int(n))
}

#[test]
fn the_new_words_are_reserved_everywhere_a_name_is_bound() {
    for w in ["do", "cond", "else", "->>"] {
        assert!(KEYWORDS.contains(&w), "{w}");
        for src in [
            format!("(def {w} 1)"),
            format!("(def f (fn ({w}) 1))"),
            format!("(def f (let (({w} 1)) 2))"),
            format!("(def f (fn (x) (match x ({w} 1))))"),
            format!("(law {w} (fn (x) true))"),
        ] {
            let ds = parse_forms(&src).unwrap_err();
            assert_eq!(ds[0].code, "parse.reserved_word", "{src}: {ds:?}");
        }
        // Not a value either.
        assert_eq!(err(&format!("(f {w})")).0, "parse.reserved_word", "{w}");
    }
}

#[test]
fn do_is_one_let_with_discarding_binders() {
    assert_eq!(ex("(do x)").unwrap(), v("x"));
    assert_eq!(
        ex("(do (p 1) (p 2) 3)").unwrap(),
        Expr::Let(
            vec![
                ("_".into(), Expr::App(Box::new(v("p")), vec![int(1)])),
                ("_".into(), Expr::App(Box::new(v("p")), vec![int(2)])),
            ],
            Box::new(int(3)),
        )
    );
    // The same node as the let it stands for: same core, same hash.
    assert_eq!(
        ex("(do a b c)").unwrap(),
        ex("(let ((_ a) (_ b)) c)").unwrap()
    );
}

#[test]
fn do_errors_have_the_expansions_paths() {
    let (code, path) = err("(do)");
    assert_eq!(
        (code.as_str(), path.as_deref()),
        ("parse.bad_form", Some("e"))
    );
    assert!(
        ex("(do)")
            .unwrap_err()
            .hint
            .unwrap()
            .contains("at least one")
    );
    assert_eq!(
        err("(do 1 Nil 2)"),
        ("parse.bare_constructor".into(), Some("e/bind[1]".into()))
    );
    assert_eq!(
        err("(do 1 2 Nil)"),
        ("parse.bare_constructor".into(), Some("e/let-body".into()))
    );
    assert_eq!(
        err("(do Nil)"),
        ("parse.bare_constructor".into(), Some("e".into()))
    );
}

#[test]
fn do_counts_depth_like_its_let() {
    // A `do` of n expressions nests n-1 levels, as `let` with n-1 bindings does.
    let deep = format!("(do {} 1)", "0 ".repeat(MAX_DEPTH + 1));
    assert_eq!(err(&deep).0, "parse.too_deep");
    let edge = format!("(do {} 1)", "0 ".repeat(MAX_DEPTH));
    assert!(ex(&edge).is_ok());
}

fn iff(c: Expr, t: Expr, e: Expr) -> Expr {
    Expr::If(Box::new(c), Box::new(t), Box::new(e))
}

#[test]
fn cond_is_nested_ifs() {
    assert_eq!(ex("(cond (else 3))").unwrap(), int(3));
    assert_eq!(
        ex("(cond (a 1) (b 2) (else 3))").unwrap(),
        iff(v("a"), int(1), iff(v("b"), int(2), int(3)))
    );
    assert_eq!(
        ex("(cond (a 1) (b 2) (else 3))").unwrap(),
        ex("(if a 1 (if b 2 3))").unwrap()
    );
}

#[test]
fn cond_paths_are_the_ifs() {
    assert_eq!(err("(cond (Nil 1) (else 2))").1.as_deref(), Some("e/cond"));
    assert_eq!(err("(cond (a Nil) (else 2))").1.as_deref(), Some("e/then"));
    assert_eq!(
        err("(cond (a 1) (Nil 2) (else 3))").1.as_deref(),
        Some("e/else/cond")
    );
    assert_eq!(
        err("(cond (a 1) (b 2) (else Nil))").1.as_deref(),
        Some("e/else/else")
    );
}

#[test]
fn cond_shape_errors() {
    let cases = [
        ("(cond)", "e", "ends with an (else EXPR)"),
        ("(cond (a 1))", "e", "needs a final (else EXPR)"),
        ("(cond (a 1) (b 2))", "e/else", "needs a final (else EXPR)"),
        ("(cond (else 1) (a 2))", "e", "must be the last clause"),
        (
            "(cond (a 1) (else 1) (else 2))",
            "e/else",
            "must be the last clause",
        ),
        ("(cond (a) (else 1))", "e", "parenthesised (TEST EXPR)"),
        (
            "(cond (a 1 2) (else 1))",
            "e",
            "wrap several expressions in (do",
        ),
        ("(cond a (else 1))", "e", "parenthesised (TEST EXPR)"),
        ("(cond [a 1] (else 2))", "e", "parenthesised (TEST EXPR)"),
        ("(cond (else) (a 2))", "e", "must be the last clause"),
        ("(cond (a 1) (else))", "e/else", "(else EXPR)"),
        ("(cond (a 1) (else 1 2))", "e/else", "(else EXPR)"),
    ];
    for (src, path, says) in cases {
        let d = ex(src).unwrap_err();
        assert_eq!(d.code, "parse.bad_form", "{src}");
        assert_eq!(d.path.as_deref(), Some(path), "{src}");
        let text = format!("{} {:?} {:?}", d.message, d.expected, d.hint);
        assert!(text.contains(says), "{src}: {text}");
    }
}

/// Read then convert, so a reader error is a `Diagnostic` too.
fn parse(src: &str) -> Result<Expr, Diagnostic> {
    match read_all(src) {
        Ok(forms) => expr_from(&forms[0], &AstPath::root("e")),
        Err(d) => Err(d),
    }
}

#[test]
fn cond_counts_depth_like_its_nested_ifs() {
    let cond = |k: usize| format!("(cond {}(else 0))", "(a 1) ".repeat(k));
    // The nested `if`s built as a Sexpr, since the reader's own depth limit bites first as text.
    let nested = |k: usize| {
        let sym = |s: &str| Sexpr::Symbol(s.into());
        let mut e = Sexpr::Int(0);
        for _ in 0..k {
            e = Sexpr::List(vec![sym("if"), sym("a"), Sexpr::Int(1), e]);
        }
        expr_from(&e, &AstPath::root("e"))
    };
    for k in [MAX_DEPTH, MAX_DEPTH + 1] {
        assert_eq!(
            parse(&cond(k)).is_ok(),
            nested(k).is_ok(),
            "cond and nested if disagree at {k}"
        );
    }
    assert!(parse(&cond(MAX_DEPTH)).is_ok());
    assert_eq!(
        parse(&cond(MAX_DEPTH + 1)).unwrap_err().code,
        "parse.too_deep"
    );
}

#[test]
fn cond_nested_in_body_position_counts_like_if_and_never_overflows() {
    let sym = |s: &str| Sexpr::Symbol(s.into());
    // `(cond (a INNER) (else 0))` and `(if a INNER 0)`, n deep, built as Sexprs so the
    // reader's own depth limit doesn't get there first.
    let nest = |n: usize, cond: bool| {
        let mut e = Sexpr::Int(1);
        for _ in 0..n {
            e = if cond {
                Sexpr::List(vec![
                    sym("cond"),
                    Sexpr::List(vec![sym("a"), e]),
                    Sexpr::List(vec![sym("else"), Sexpr::Int(0)]),
                ])
            } else {
                Sexpr::List(vec![sym("if"), sym("a"), e, Sexpr::Int(0)])
            };
        }
        expr_from(&e, &AstPath::root("e"))
    };
    // The boundary is within a few levels of MAX_DEPTH; start the search just below it.
    let mut max = MAX_DEPTH - 8;
    while nest(max + 1, false).is_ok() {
        max += 1;
    }
    assert!(
        nest(max, false).is_ok(),
        "the search starts below the boundary"
    );
    for n in [max, max + 1] {
        assert_eq!(
            nest(n, true).is_ok(),
            nest(n, false).is_ok(),
            "cond and if differ at {n}"
        );
    }
    assert!(nest(max, true).is_ok());
    let d = nest(max + 1, true).unwrap_err();
    assert_eq!(d.code, "parse.too_deep");
    assert!(d.path.is_some(), "convert's error carries a path: {d:?}");
    // Far past the limit: the error comes back without the debug stack overflowing.
    assert_eq!(nest(4000, true).unwrap_err().code, "parse.too_deep");
}

#[test]
fn thread_last_appends_the_value_to_each_step() {
    assert_eq!(ex("(->> x)").unwrap(), v("x"));
    assert_eq!(
        ex("(->> xs (filter even?) (map inc) (take 3))").unwrap(),
        ex("(take 3 (map inc (filter even? xs)))").unwrap()
    );
    // A bare step is called with the value; a constructor is applied to it.
    assert_eq!(ex("(->> x f)").unwrap(), ex("(f x)").unwrap());
    assert_eq!(
        ex("(->> 5 show println)").unwrap(),
        ex("(println (show 5))").unwrap()
    );
    assert_eq!(ex("(->> 5 Some)").unwrap(), ex("(Some 5)").unwrap());
    assert_eq!(ex("(->> 5 (Pair 1))").unwrap(), ex("(Pair 1 5)").unwrap());
    // `(f)` as a step is `(f x)`, not `(f unit)`.
    assert_eq!(ex("(->> x (f))").unwrap(), ex("(f x)").unwrap());
}

#[test]
fn thread_last_paths_are_the_expansions() {
    // (g (f Nil)): f's call is g's arg[0]; Nil is f's arg[0].
    assert_eq!(err("(->> Nil f g)").1.as_deref(), Some("e/arg[0]/arg[0]"));
    // (g 1 (f 2 x)): the first step's argument.
    assert_eq!(
        err("(->> x (f Nil) (g 1))").1.as_deref(),
        Some("e/arg[1]/arg[0]")
    );
}

#[test]
fn thread_last_refuses_special_form_steps() {
    for (src, says) in [
        ("(->>)", "(->> EXPR STEP ...)"),
        ("(->> x ())", "step 1"),
        ("(->> x (fn (y) y))", "((fn (y) …))"),
        ("(->> x f (let ((a 1)) a))", "step 2"),
        ("(->> x (let ((a 1)) a))", "`let`"),
        ("(->> x (if a b))", "`if`"),
        ("(->> x (->> f))", "`->>`"),
    ] {
        let d = ex(src).unwrap_err();
        assert_eq!(d.code, "parse.bad_form", "{src}");
        assert_eq!(d.path.as_deref(), Some("e"), "{src}");
        let text = format!("{} {:?} {:?}", d.message, d.expected, d.hint);
        assert!(text.contains(says), "{src}: {text}");
    }
}

#[test]
fn thread_last_refuses_a_step_list_wider_than_the_limit() {
    let sym = |n: &str| Sexpr::Symbol(n.into());
    let pipe = |steps: usize| {
        let mut items = vec![sym("->>"), sym("x")];
        items.extend((0..steps).map(|_| sym("f")));
        Sexpr::List(items)
    };
    let d = expr_from(&pipe(1025), &AstPath::root("e")).unwrap_err();
    assert_eq!(d.code, "parse.too_large");
    assert_eq!(d.path.as_deref(), Some("e"));
}
