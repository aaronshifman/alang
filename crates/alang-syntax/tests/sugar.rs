// Test helpers return `Diagnostic` by value, same as the library (see the allow in src/lib.rs).
#![allow(clippy::result_large_err)]

use alang_syntax::*;
use proptest::prelude::*;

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
    for (src, tail) in [
        ("(->> x ())", "step 1 is ()"),
        ("(->> x (fn (y) y))", "step 1 is a `fn` form"),
        ("(->> x f (let ((a 1)) a))", "step 2 is a `let` form"),
        ("(->> x (if a b))", "step 1 is a `if` form"),
        ("(->> x (->> f))", "step 1 is a `->>` form"),
        ("(->> x (_ 1))", "step 1 is a `_` form"),
        ("(->> x do)", "step 1 is the keyword `do`"),
        ("(->> x ->>)", "step 1 is the keyword `->>`"),
        ("(->> x quote)", "step 1 is the keyword `quote`"),
        ("(->> x f let)", "step 2 is the keyword `let`"),
        ("(->> x true)", "step 1 is the keyword `true`"),
        ("(->> x _)", "step 1 is the keyword `_`"),
    ] {
        let d = ex(src).unwrap_err();
        assert_eq!(d.code, "parse.bad_form", "{src}");
        assert_eq!(d.path.as_deref(), Some("e"), "{src}");
        assert_eq!(d.message, format!("malformed `->>`: {tail}"), "{src}");
        assert_eq!(d.expected.as_deref(), Some("(->> EXPR STEP ...)"), "{src}");
        let hint = d.hint.unwrap_or_default();
        assert!(hint.contains("((fn (y) …))"), "{src}: {hint}");
    }
    let d = ex("(->>)").unwrap_err();
    assert_eq!(d.code, "parse.bad_form");
    assert_eq!(d.expected.as_deref(), Some("(->> EXPR STEP ...)"));
    assert_eq!(d.path.as_deref(), Some("e"));
}

#[test]
fn thread_last_errors_nested_in_a_call_have_that_calls_path() {
    assert_eq!(
        err("(f (->> x ()))"),
        ("parse.bad_form".into(), Some("e/arg[0]".into()))
    );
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

fn pipe_sexpr(steps: usize) -> Sexpr {
    let sym = |n: &str| Sexpr::Symbol(n.into());
    let mut items = vec![sym("->>"), sym("x")];
    items.extend((0..steps).map(|_| sym("f")));
    Sexpr::List(items)
}

fn nested_apps(k: usize) -> Sexpr {
    let sym = |n: &str| Sexpr::Symbol(n.into());
    let mut e = sym("x");
    for _ in 0..k {
        e = Sexpr::List(vec![sym("f"), e]);
    }
    e
}

#[test]
fn thread_last_counts_depth_like_its_nested_applications() {
    let conv = |e: &Sexpr| expr_from(e, &AstPath::root("e"));
    // MAX_DEPTH steps over a base `m` calls deep: the same tree as `m + MAX_DEPTH` nested
    // calls. The width cap allows MAX_DEPTH steps, so the boundary is depth's alone.
    let pipe_over = |m: usize, steps: usize| {
        let mut e = pipe_sexpr(steps);
        if let Sexpr::List(items) = &mut e {
            items[1] = nested_apps(m);
        }
        e
    };
    for m in [0, 1, 2] {
        assert_eq!(
            conv(&pipe_over(m, MAX_DEPTH)).is_ok(),
            conv(&nested_apps(m + MAX_DEPTH)).is_ok(),
            "->> and nested calls disagree at base {m}"
        );
    }
    assert!(conv(&pipe_over(0, MAX_DEPTH)).is_ok());
    let d = conv(&pipe_over(1, MAX_DEPTH)).unwrap_err();
    assert_eq!(d.code, "parse.too_deep");
    assert!(d.path.is_some(), "{d:?}");
}

#[test]
fn thread_last_width_limit_wins_over_depth() {
    // MAX_WIDTH steps pass the width cap (it refuses only more than MAX_WIDTH), and a
    // pipeline that long is exactly MAX_DEPTH calls deep, which is allowed. One more step
    // would be too deep as well, but the width cap is checked first, so `too_large` wins,
    // before any expansion is built.
    let conv = |e: &Sexpr| expr_from(e, &AstPath::root("e"));
    assert!(conv(&pipe_sexpr(1024)).is_ok());
    assert!(conv(&nested_apps(1025)).is_err());
    assert_eq!(conv(&pipe_sexpr(1025)).unwrap_err().code, "parse.too_large");
}

#[test]
fn thread_last_nested_deep_in_an_argument_errors_without_overflowing() {
    // 2000 levels is 4000 Sexpr levels, past the reader's MAX_DEPTH, so only a hand-built
    // tree gets here.
    let sym = |n: &str| Sexpr::Symbol(n.into());
    let mut e = sym("x");
    for _ in 0..2000 {
        e = Sexpr::List(vec![sym("f"), Sexpr::List(vec![sym("->>"), e, sym("g")])]);
    }
    let d = expr_from(&e, &AstPath::root("e")).unwrap_err();
    assert_eq!(d.code, "parse.too_deep");
}

/// The expansion `(->> x s1 ... sn)` stands for, built here independently of the converter: a
/// list step `(h a ...)` becomes `(h a ... acc)`, any other step `f` becomes `(f acc)`. Every
/// nested `->>` is expanded too, so the result has none.
fn expand_threads(s: &Sexpr) -> Sexpr {
    match s {
        Sexpr::List(items) if matches!(items.first(), Some(Sexpr::Symbol(h)) if h == "->>") => {
            let mut acc = expand_threads(&items[1]);
            for step in &items[2..] {
                acc = match expand_threads(step) {
                    Sexpr::List(mut call) => {
                        call.push(acc);
                        Sexpr::List(call)
                    }
                    f => Sexpr::List(vec![f, acc]),
                };
            }
            acc
        }
        Sexpr::List(items) => Sexpr::List(items.iter().map(expand_threads).collect()),
        Sexpr::Bracket(items) => Sexpr::Bracket(items.iter().map(expand_threads).collect()),
        other => other.clone(),
    }
}

mod thread_gen {
    use alang_syntax::Sexpr;
    use proptest::prelude::*;

    fn sym(s: &str) -> Sexpr {
        Sexpr::Symbol(s.into())
    }

    /// Values, and values that fail to convert: a bare constructor, an out-of-range integer, a
    /// bracket.
    fn leaf() -> impl Strategy<Value = Sexpr> {
        prop_oneof![
            8 => Just(sym("f")),
            4 => Just(sym("x")),
            2 => Just(Sexpr::Int(1)),
            1 => Just(Sexpr::Str("s".into())),
            1 => Just(sym("Some")),
            1 => Just(Sexpr::Int(i64::MAX)),
            1 => Just(Sexpr::Bracket(vec![])),
        ]
    }

    /// Steps `step_problem` accepts: bare functions and constructors, literals and brackets as
    /// functions, `(f)`, `(C)`, calls and constructor applications with arguments, and calls
    /// whose head is any expression (a nested `->>` included).
    fn step(inner: BoxedStrategy<Sexpr>) -> impl Strategy<Value = Sexpr> {
        let call = |h: &'static str, inner: BoxedStrategy<Sexpr>| {
            prop::collection::vec(inner, 0..4).prop_map(move |mut a| {
                a.insert(0, sym(h));
                Sexpr::List(a)
            })
        };
        prop_oneof![
            3 => Just(sym("f")),
            1 => Just(sym("C")),
            1 => Just(Sexpr::Int(3)),
            1 => Just(Sexpr::Bracket(vec![])),
            2 => Just(Sexpr::List(vec![sym("f")])),
            1 => Just(Sexpr::List(vec![sym("C")])),
            3 => call("g", inner.clone()),
            2 => call("C", inner.clone()),
            2 => (inner.clone(), prop::collection::vec(inner, 0..3)).prop_map(|(h, mut a)| {
                a.insert(0, h);
                Sexpr::List(a)
            }),
        ]
    }

    /// Expressions rich in `->>`: as an input, an argument, a step's head and a whole step's
    /// argument.
    pub fn expr() -> impl Strategy<Value = Sexpr> {
        leaf().prop_recursive(10, 200, 5, |inner| {
            let b = inner.clone().boxed();
            prop_oneof![
                5 => (inner.clone(), prop::collection::vec(step(b), 0..5)).prop_map(|(x, st)| {
                    let mut v = vec![sym("->>"), x];
                    v.extend(st);
                    Sexpr::List(v)
                }),
                2 => prop::collection::vec(inner.clone(), 0..4).prop_map(|mut a| {
                    a.insert(0, sym("f"));
                    Sexpr::List(a)
                }),
                1 => prop::collection::vec(inner, 0..3).prop_map(|mut a| {
                    a.insert(0, sym("C"));
                    Sexpr::List(a)
                }),
            ]
        })
    }
}

/// `e` desugared `k` levels down, with a short path: the body of a `fn` with `k` parameters.
fn under_params(e: &Sexpr, k: usize) -> Sexpr {
    if k == 0 {
        return e.clone();
    }
    let params = vec![Sexpr::Symbol("_".into()); k];
    Sexpr::List(vec![
        Sexpr::Symbol("fn".into()),
        Sexpr::List(params),
        e.clone(),
    ])
}

#[test]
fn thread_last_converts_exactly_as_its_expansion() {
    use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
    type Outcome = Result<Expr, (String, Option<String>, String)>;
    let conv = |e: &Sexpr| -> Outcome {
        expr_from(e, &AstPath::root("e")).map_err(|d| (d.code, d.path, d.message))
    };
    let config = Config {
        cases: 300,
        failure_persistence: None,
        ..Config::default()
    };
    let rng = TestRng::deterministic_rng(RngAlgorithm::ChaCha);
    let mut runner = TestRunner::new_with_rng(config, rng);
    let seen = std::cell::RefCell::new(std::collections::BTreeSet::new());
    runner
        .run(&thread_gen::expr(), |e| {
            let x = expand_threads(&e);
            // Both at `k` levels down.
            let same = |k: usize| -> Result<bool, TestCaseError> {
                let got = conv(&under_params(&e, k));
                seen.borrow_mut().insert(match &got {
                    Ok(_) => "ok".to_string(),
                    Err((code, _, _)) => code.clone(),
                });
                let ok = got.is_ok();
                prop_assert_eq!(got, conv(&under_params(&x, k)), "{} levels down: {}", k, e);
                Ok(ok)
            };
            if same(0)? {
                // Where the expansion first hits the depth limit (it does by MAX_DEPTH + 1
                // levels down), both must agree on each side of it: off-by-one depths show.
                let (mut lo, mut hi) = (0, MAX_DEPTH + 1);
                while hi - lo > 1 {
                    let mid = (lo + hi) / 2;
                    if conv(&under_params(&x, mid)).is_ok() {
                        lo = mid;
                    } else {
                        hi = mid;
                    }
                }
                same(lo)?;
                same(hi)?;
            }
            Ok(())
        })
        .unwrap();
    // The generator reaches success, the depth limit and the leaves' own errors.
    let seen = seen.into_inner();
    for want in [
        "ok",
        "parse.too_deep",
        "parse.bare_constructor",
        "parse.int_out_of_range",
    ] {
        assert!(seen.contains(want), "no case gave {want}: {seen:?}");
    }
}

fn read1(src: &str) -> Result<Sexpr, Diagnostic> {
    read_all(src).map(|mut v| v.remove(0))
}

#[test]
fn interpolation_expands_to_string_append() {
    let same = |a: &str, b: &str| assert_eq!(read1(a).unwrap(), read1(b).unwrap(), "{a}");
    same("#f\"\"", "\"\"");
    same("#f\"plain\"", "\"plain\"");
    same("#f\"{s}\"", "(the String s)");
    same(
        "#f\"total: {(show n)} items\"",
        "(string-append \"total: \" (string-append (show n) \" items\"))",
    );
    same("#f\"{a}{b}\"", "(string-append a b)");
    same("#f\"{{x}} \\n {{\"", "\"{x} \\n {\"");
    same(
        "#f\"a{ (f \"}\" ) }b\"",
        "(string-append \"a\" (string-append (f \"}\") \"b\"))",
    );
    same(
        "#f\"<{#f\"{x}!\"}>\"",
        "(string-append \"<\" (string-append (string-append x \"!\") \">\"))",
    );
    // A plain string is untouched: braces are text.
    same("\"{x}\"", "\"{x}\"");
}

#[test]
fn interpolation_errors() {
    for (src, code, says, offset) in [
        ("#f\"a{}b\"", "parse.bad_interpolation", "empty", 4),
        ("#f\"a{ }b\"", "parse.bad_interpolation", "empty", 4),
        ("#f\"a}b\"", "parse.bad_interpolation", "}}", 4),
        (
            "#f\"{a b}\"",
            "parse.bad_interpolation",
            "one expression",
            3,
        ),
        ("#f\"{a\"", "parse.bad_interpolation", "one expression", 3),
        ("#f\"x{", "parse.bad_interpolation", "one expression", 4),
        (
            "#f\"abc",
            "parse.unexpected_eof",
            "unterminated interpolated string",
            0,
        ),
        ("#f\"\\q\"", "parse.bad_escape", "escape", 3),
    ] {
        let d = read1(src).unwrap_err();
        assert_eq!(d.code, code, "{src}: {d:?}");
        assert!(
            d.message.contains(says) || d.hint.as_deref().unwrap_or("").contains(says),
            "{src}: {d:?}"
        );
        assert_eq!(d.offset, Some(offset), "{src}");
    }
}

#[test]
fn a_bare_f_stays_a_bad_literal() {
    for src in ["#f", "#foo", "#f x"] {
        assert_eq!(read1(src).unwrap_err().code, "parse.bad_literal", "{src}");
    }
}

#[test]
fn nested_interpolation_is_depth_bounded() {
    // Debug-build reader frames are large; use a bigger stack than the default test thread.
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            let mut s = "x".to_string();
            for _ in 0..(MAX_DEPTH + 2) {
                s = format!("#f\"{{{s}}}\"");
            }
            assert_eq!(read1(&s).unwrap_err().code, "parse.too_deep");
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn interpolation_pieces_are_bounded_by_the_depth() {
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            // n pieces nest n-1 string-appends: the most that fit is MAX_DEPTH + 1 pieces.
            let src = |n: usize| format!("#f\"{}\"", "{a}".repeat(n));
            assert!(read1(&src(MAX_DEPTH + 1)).is_ok());
            let d = read1(&src(MAX_DEPTH + 2)).unwrap_err();
            assert_eq!(d.code, "parse.too_deep");
            assert!(d.hint.unwrap().contains("split it"));
            // The overflowing piece is where the error points: the last `{`.
            assert_eq!(d.offset, Some(3 + 3 * (MAX_DEPTH + 1)));
            // A literal run counts as a piece too, and the error points at its start.
            let lits = format!("#f\"{}z\"", "{a}".repeat(MAX_DEPTH + 1));
            let d = read1(&lits).unwrap_err();
            assert_eq!(d.code, "parse.too_deep");
            assert_eq!(d.offset, Some(3 + 3 * (MAX_DEPTH + 1)));
            // The enclosing depth counts: inside one list, one fewer piece fits.
            let inner = |n: usize| format!("(f {})", src(n));
            assert!(read1(&inner(MAX_DEPTH)).is_ok());
            assert_eq!(
                read1(&inner(MAX_DEPTH + 1)).unwrap_err().code,
                "parse.too_deep"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn holes_span_lines_hold_comments_and_literals() {
    let same = |a: &str, b: &str| assert_eq!(read1(a).unwrap(), read1(b).unwrap(), "{a}");
    same(
        "#f\"a{\n x\n}b\"",
        "(string-append \"a\" (string-append x \"b\"))",
    );
    same("#f\"{\n; a comment\n x}\"", "(the String x)");
    same("#f\"{1}\"", "(the String 1)");
    same("#f\"{-1.5}\"", "(the String -1.5)");
    same("#f\"{#\\a}\"", "(the String #\\a)");
    same("#f\"{#\\}}\"", "(the String #\\})");
    // #nan is not equal to itself, so look at the shape.
    let Sexpr::List(items) = read1("#f\"{#nan}\"").unwrap() else {
        panic!("not a list")
    };
    assert!(matches!(items.as_slice(), [_, _, Sexpr::Float(x)] if x.is_nan()));
    // A comment on the hole's line swallows its closing brace.
    let d = read1("#f\"{x ;c}\"").unwrap_err();
    assert_eq!(
        (d.code.as_str(), d.offset),
        ("parse.bad_interpolation", Some(3))
    );
    assert_eq!(read1("#f\"{#}\"").unwrap_err().code, "parse.bad_literal");
}

#[test]
fn a_brace_after_an_interpolated_string_is_ordinary_again() {
    // `holes` is back to 0: `b}` is one symbol.
    let forms = read_all("#f\"{x}\" b}").unwrap();
    assert_eq!(forms[1], Sexpr::Symbol("b}".to_string()));
}

#[test]
fn a_stray_close_brace_inside_a_hole_is_an_error_not_a_hang() {
    for (src, offset) in [
        ("#f\"{(f a})\"", 8),
        ("#f\"{(f })\"", 7),
        ("#f\"{[a}]\"", 6),
        ("#f\"{(})\"", 5),
    ] {
        let d = read1(src).unwrap_err();
        assert_eq!(d.code, "parse.unbalanced", "{src}: {d:?}");
        assert_eq!(d.offset, Some(offset), "{src}");
    }
    assert_eq!(
        read1("#f\"{#\\}}\"").unwrap(),
        read1("(the String #\\})").unwrap()
    );
}

#[test]
fn a_discarding_let_prints_as_do_and_reads_back() {
    for (src, printed) in [
        ("(do (p 1) (p 2) 3)", "(do (p 1) (p 2) 3)"),
        ("(let ((_ (p 1))) 2)", "(do (p 1) 2)"),
        ("(let ((_ a)) (let ((_ b)) c))", "(do a (do b c))"),
        ("(let ((_ a) (_ b)) c)", "(do a b c)"),
        ("(f (let ((_ a)) b) c)", "(f (do a b) c)"),
        ("(let ((_ a) (x b)) x)", "(let ((_ a) (x b)) x)"),
        ("(cond (a 1) (else 2))", "(if a 1 2)"),
        ("(->> x f g)", "(g (f x))"),
    ] {
        let e = ex(src).unwrap();
        let text = e.to_sexpr().to_string();
        assert_eq!(text, printed, "{src}");
        assert_eq!(ex(&text).unwrap(), e, "{src}");
    }
}
