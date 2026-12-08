//! Typed holes (TH1): inference and the basic report.

use alang_syntax::{parse_expr, parse_program};
use alang_types::*;

fn test_env() -> Env {
    Env::new()
}

fn checked(src: &str) -> Checked {
    let forms = parse_program(src).unwrap();
    check_program(&test_env(), &forms).unwrap_or_else(|e| panic!("{e:#?}"))
}

fn reports(src: &str, def: &str) -> Vec<HoleReport> {
    checked(src)
        .defs
        .into_iter()
        .find(|d| d.name == def)
        .unwrap()
        .holes
}

fn locals(v: &[(&str, &str)]) -> Vec<(String, String)> {
    v.iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect()
}

#[test]
fn a_hole_takes_its_contexts_type() {
    let r = reports("(def f : (-> Int Int) (fn (x) (+ x ?)))", "f");
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].expected, "Int");
    assert_eq!(r[0].paths, vec!["f/body/fn-body/arg[1]".to_string()]);
    assert_eq!(r[0].locals, locals(&[("x", "Int")]));
    assert_eq!(r[0].label(), "?1");
    // The local, then one-argument fills (all exact: the hole is an Int), nearest first by
    // text; `(f x)` would recurse, so it comes after every other fill and is cut.
    assert_eq!(
        texts(&r[0]),
        ["x", "(bit-count x)", "(bit-not x)", "(hash x)", "(% x x)"]
    );
}

#[test]
fn an_unconstrained_hole_is_generalized() {
    let c = checked("(def f (fn (x) ?))");
    let d = &c.defs[0];
    assert_eq!(d.holes[0].expected, "b");
    assert_eq!(d.holes[0].locals, locals(&[("x", "a")]));
    // f itself is polymorphic and stored with its holes.
    assert_eq!(d.scheme.vars.len(), 2);
}

#[test]
fn a_hole_as_a_function_gets_an_arrow() {
    let r = reports("(def g : (-> Int String) (fn (n) (? n)))", "g");
    assert_eq!(r[0].expected, "(-> Int String)");
}

#[test]
fn the_effect_row_at_the_hole_is_reported() {
    let r = reports(
        "(def p : (-> String (! [io exn] Unit)) (fn (s) (do (println s) ?)))",
        "p",
    );
    assert_eq!(r[0].expected, "Unit");
    assert_eq!(r[0].effects, "[io exn]");
}

#[test]
fn named_holes_are_one_hole() {
    let r = reports("(def f : (-> Int Int) (fn (x) (+ ?n (* 2 ?n))))", "f");
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].name.as_deref(), Some("n"));
    assert_eq!(r[0].label(), "?n");
    assert_eq!(r[0].index, 1);
    assert_eq!(r[0].paths.len(), 2);
}

#[test]
fn named_holes_must_agree() {
    let forms = parse_program("(def f (fn (x) (if ?c (+ ?c 1) 0)))").unwrap();
    let errs = check_program(&test_env(), &forms).unwrap_err();
    assert_eq!(errs[0].code, "type.mismatch");
    assert!(
        errs[0].hint.as_deref().unwrap_or("").contains("same hole"),
        "{errs:#?}"
    );
}

#[test]
fn locals_shadow_and_hide_by_stage() {
    let r = reports("(def f (fn (x) (let ((x \"s\") (y 1)) ?)))", "f");
    assert_eq!(r[0].locals, locals(&[("y", "Int"), ("x", "String")]));
    // A quoted lambda's parameter is a stage up: not a local of a hole in its splice.
    let r = reports("(def q (fn (y) (quote (fn (z) (splice ?)))))", "q");
    assert_eq!(r[0].locals, locals(&[("y", "a")]));
    assert_eq!(r[0].expected, "(Code b)");
}

#[test]
fn letrec_functions_are_locals_at_a_hole() {
    // In the letrec's body.
    let r = reports(
        "(def f (fn (k) (letrec ((go (fn (n) (+ n k)))) (go ?))))",
        "f",
    );
    assert_eq!(r[0].expected, "Int");
    assert_eq!(r[0].locals, locals(&[("go", "(-> Int Int)"), ("k", "Int")]));
    // In a member's own body: the members are in scope there too.
    let r = reports(
        "(def f (fn (k) (letrec ((go (fn (n) (+ n ?)))) (go k))))",
        "f",
    );
    let names: Vec<&str> = r[0].locals.iter().map(|(n, _)| n.as_str()).collect();
    assert_eq!(names, vec!["n", "go", "k"]);
}

#[test]
fn a_hole_is_a_value() {
    let c = checked("(def x ?)");
    assert_eq!(c.defs[0].scheme.vars.len(), 1);
    assert_eq!(c.defs[0].holes[0].expected, "a");
}

#[test]
fn a_hole_leaving_a_non_value_open_is_the_value_restriction() {
    let forms = parse_program("(def r (ref ?))").unwrap();
    let errs = check_program(&test_env(), &forms).unwrap_err();
    assert_eq!(errs[0].code, "type.value_restriction");
    assert_eq!(
        errs[0].hint.as_deref(),
        Some("the hole ?1 leaves this type open; annotate the definition with its type")
    );
    // Every hole that leaves it open is named, a named one once; `?c` is a Bool, so it is not.
    let forms = parse_program("(def r (ref (if ?c ?v (if true ? ?v))))").unwrap();
    let errs = check_program(&test_env(), &forms).unwrap_err();
    assert_eq!(errs[0].code, "type.value_restriction");
    assert_eq!(
        errs[0].hint.as_deref(),
        Some("the holes ?v, ?3 leave this type open; annotate the definition with its type")
    );
}

#[test]
fn a_let_does_not_generalize_a_named_hole() {
    // `?n` first occurs inside `g`, which the let generalizes; its other occurrence is the same
    // hole, so it cannot be Bool in one place and Int in the other.
    let forms = parse_program("(def h (fn (x) (let ((g (fn (y) ?n))) (if (g 1) ?n 0))))").unwrap();
    let errs = check_program(&test_env(), &forms).unwrap_err();
    assert_eq!(errs[0].code, "type.mismatch", "{errs:#?}");
}

#[test]
fn a_named_hole_first_met_in_a_let_agrees_outside_it() {
    let r = reports(
        "(def h (fn (x) (let ((g (fn (y) ?n))) (if (g 1) ?n false))))",
        "h",
    );
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].label(), "?n");
    assert_eq!(r[0].expected, "Bool");
    assert_eq!(r[0].paths.len(), 2);
}

#[test]
fn anonymous_holes_in_a_let_are_still_generalized() {
    // Each `?` is its own hole: `g` is polymorphic, so both uses check.
    let r = reports(
        "(def h (fn (x) (let ((g (fn (y) ?))) (if (g 1) (g 2) 0))))",
        "h",
    );
    assert_eq!(r.len(), 1);
    assert_eq!(r[0].expected, "c");
}

#[test]
fn holes_in_quotes_are_refused() {
    let forms = parse_program("(def q (quote (+ 1 ?)))").unwrap();
    assert_eq!(
        check_program(&test_env(), &forms).unwrap_err()[0].code,
        "type.hole_in_quote"
    );
}

#[test]
fn errors_elsewhere_are_still_reported() {
    let forms = parse_program("(def f (fn (x) (+ ? \"s\")))").unwrap();
    assert_eq!(
        check_program(&test_env(), &forms).unwrap_err()[0].code,
        "type.mismatch"
    );
}

#[test]
fn core_carries_the_hole() {
    let c = checked("(def f (fn (x) ?k))");
    let Core::Lam { body, .. } = &c.defs[0].body else {
        panic!()
    };
    assert_eq!(
        **body,
        Core::Hole {
            name: Some("k".into()),
            index: 1
        }
    );
}

#[test]
fn defs_without_holes_have_no_reports() {
    assert!(checked("(def f (fn (x) x))").defs[0].holes.is_empty());
}

#[test]
fn an_expression_reports_its_holes() {
    let d = check_expr(&test_env(), &parse_expr("(+ 1 ?)").unwrap()).unwrap();
    assert_eq!(d.holes.len(), 1);
    assert_eq!(d.holes[0].expected, "Int");
}

#[test]
fn a_polymorphic_let_local_prints_its_forall() {
    let r = reports("(def k (fn (x) (let ((id (fn (z) z))) ?)))", "k");
    assert_eq!(
        r[0].locals,
        locals(&[("id", "(forall (a) (-> a a))"), ("x", "b")])
    );
    assert_eq!(r[0].expected, "c");
}

#[test]
fn polymorphic_locals_get_distinct_letters() {
    // Each scheme's variables get letters of their own, and a row variable prints too.
    let r = reports(
        "(def k (fn (x) (let ((id (fn (z) z)) (fst (fn (y w) y)) (ap (fn (f) (f 1)))) ?)))",
        "k",
    );
    assert_eq!(
        r[0].locals,
        locals(&[
            ("ap", "(forall (a e) (-> (-> Int (! e a)) (! e a)))"),
            ("fst", "(forall (b c) (-> b c b))"),
            ("id", "(forall (d) (-> d d))"),
            ("x", "f"),
        ])
    );
    assert_eq!(r[0].expected, "g");
}

#[test]
fn a_letrec_member_is_monomorphic_in_its_own_body() {
    // At the hole, `go` is not generalized yet: its type shares `n`'s and the hole's.
    let r = reports(
        "(def k (fn (x) (letrec ((go (fn (n) ?))) (+ (go 1) 1))))",
        "k",
    );
    assert_eq!(
        r[0].locals,
        locals(&[("n", "a"), ("go", "(-> a b)"), ("x", "c")])
    );
    assert_eq!(r[0].expected, "b");
    let r = reports("(def k (fn (x) (letrec ((go (fn (n) ?m))) (go 1))))", "k");
    assert_eq!(
        r[0].locals,
        locals(&[("n", "a"), ("go", "(-> a b)"), ("x", "c")])
    );
    assert_eq!(r[0].expected, "b");
}

#[test]
fn a_polymorphic_letrec_member_in_the_letrec_body() {
    let r = reports("(def k (fn (x) (letrec ((go (fn (n) n))) ?)))", "k");
    assert_eq!(
        r[0].locals,
        locals(&[("go", "(forall (a) (-> a a))"), ("x", "b")])
    );
    assert_eq!(r[0].expected, "c");
}

#[test]
fn wildcard_parameters_are_not_locals() {
    let r = reports("(def f (fn (_ x) ?))", "f");
    assert_eq!(r[0].locals, locals(&[("x", "a")]));
}

#[test]
fn definitions_sharing_a_hole_name_are_independent() {
    let c = checked("(def f (fn (x) (+ x ?n))) (def g (fn (y) (if ?n y 0)))");
    assert_eq!(c.defs[0].holes[0].expected, "Int");
    assert_eq!(c.defs[1].holes[0].expected, "Bool");
}

#[test]
fn the_value_restriction_names_only_the_holes_that_leave_it_open() {
    // `?` is a String; the open type comes from `ref`, so the usual hint stays.
    let forms = parse_program("(def r (do (println ?) (ref (fn (z) z))))").unwrap();
    let errs = check_program(&test_env(), &forms).unwrap_err();
    assert_eq!(errs[0].code, "type.value_restriction");
    assert_eq!(
        errs[0].hint.as_deref(),
        Some("annotate it with a concrete type, or make it a function")
    );
}

#[test]
fn a_hole_bound_by_a_let_and_the_value_restriction() {
    let forms = parse_program("(def r (let ((u ?)) (ref u)))").unwrap();
    let errs = check_program(&test_env(), &forms).unwrap_err();
    assert_eq!(errs[0].code, "type.value_restriction");
    // `u` is generalized, so `ref` gets a fresh instance: the hole's own variable is not the
    // open one, and the usual hint stays.
    assert_eq!(
        errs[0].hint.as_deref(),
        Some("annotate it with a concrete type, or make it a function")
    );
}

#[test]
fn a_local_never_takes_a_skolems_name() {
    let r = reports(
        "(def f : (forall (a) (-> a a)) (fn (x) (let ((id (fn (z) z))) ?)))",
        "f",
    );
    assert_eq!(
        r[0].locals,
        locals(&[("id", "(forall (b) (-> b b))"), ("x", "a")])
    );
    assert_eq!(r[0].expected, "a");
}

fn texts(r: &HoleReport) -> Vec<String> {
    r.candidates
        .iter()
        .map(|c| {
            let head = match &c.head {
                CandidateHead::Local(n) | CandidateHead::Global(n) | CandidateHead::Builtin(n) => {
                    n.clone()
                }
            };
            if c.args.is_empty() {
                head
            } else {
                format!("({head} {})", c.args.join(" "))
            }
        })
        .collect()
}

#[test]
fn an_int_local_is_the_first_candidate_for_an_int_hole() {
    let r = reports("(def f : (-> Int String Int) (fn (n s) (+ 1 ?)))", "f");
    let t = texts(&r[0]);
    assert_eq!(t[0], "n");
    assert!(!t.contains(&"s".to_string()));
    assert!(t.len() <= 5);
}

#[test]
fn functions_applied_to_locals_are_candidates() {
    let r = reports(
        "(def len2 : (-> String Int) (fn (s) (string-length s)))
         (def f : (-> String Int) (fn (s) ?))",
        "f",
    );
    let t = texts(&r[0]);
    assert!(
        t.contains(&"(len2 s)".to_string()) || t.contains(&"(string-length s)".to_string()),
        "{t:?}"
    );
}

const PRINTERS: [&str; 4] = ["(print s)", "(println s)", "(eprint s)", "(eprintln s)"];

#[test]
fn effectful_functions_need_the_effects_at_the_hole() {
    // A row left out of an annotation is inferred: `(! [])` makes the body pure.
    let r = reports("(def f : (-> String (! [] Unit)) (fn (s) ?))", "f");
    let t = texts(&r[0]);
    assert!(!t.iter().any(|c| PRINTERS.contains(&c.as_str())), "{t:?}");
    // Where the row allows it, each printer is offered, first for a hole named after it.
    for p in ["print", "println", "eprint", "eprintln"] {
        let src = format!("(def g : (-> String (! [io exn] Unit)) (fn (s) ?{p}))");
        assert_eq!(texts(&reports(&src, "g")[0])[0], format!("({p} s)"));
    }
}

#[test]
fn names_close_to_the_holes_name_rank_first() {
    let r = reports(
        "(def total : (-> Int Int) (fn (x) x))
         (def other : (-> Int Int) (fn (x) x))
         (def f : (-> Int Int) (fn (n) (+ 0 ?totl)))",
        "f",
    );
    let t = texts(&r[0]);
    let pos = |s: &str| t.iter().position(|c| c == s);
    assert!(pos("(total n)").is_some(), "{t:?}");
    assert!(
        pos("(total n)") < pos("(other n)").or(Some(usize::MAX)),
        "{t:?}"
    );
}

#[test]
fn candidates_never_change_the_definitions_type() {
    let c = checked("(def f (fn (x) (+ x ?)))");
    assert_eq!(type_text(&c.defs[0].scheme.to_surface()), "(-> Int Int)");
    assert_eq!(texts(&c.defs[0].holes[0])[0], "x");
}

#[test]
fn exact_fills_rank_before_ones_that_narrow_the_hole() {
    // The hole is any `b`: `(abyss x)` leaves it so (and sorts first), making `x` a `Ref`;
    // `(string-length s)` would make it Int.
    let r = reports(
        "(def abyss : (forall (a) (-> (Ref a) a)) (fn (r) (ref-get r)))
         (def f (fn (x s) (do (string-length s) ?)))",
        "f",
    );
    let t = texts(&r[0]);
    let pos = |s: &str| t.iter().position(|c| c == s);
    assert!(pos("(abyss x)").is_some(), "{t:?}");
    assert!(
        pos("(abyss x)") < pos("(string-length s)").or(Some(usize::MAX)),
        "{t:?}"
    );
}

#[test]
fn functions_that_never_return_are_no_fills() {
    // `panic`'s result `a` is in none of its arguments: it fits anything by never returning.
    let r = reports("(def f (fn (x s) (do (string-length s) ?)))", "f");
    let t = texts(&r[0]);
    assert!(t.contains(&"x".to_string()), "{t:?}");
    assert!(!t.iter().any(|c| c.starts_with("(panic ")), "{t:?}");
    assert!(!t.iter().any(|c| c.starts_with("(exit ")), "{t:?}");
    // Not even where its effect is allowed and the hole's type is known.
    let r = reports("(def g : (-> String (! [io exn] Int)) (fn (s) ?))", "g");
    let t = texts(&r[0]);
    assert!(!t.iter().any(|c| c.starts_with("(panic ")), "{t:?}");
    // A user helper of the same shape is left out too; `await`'s `a` is in its argument.
    let r = reports(
        "(def absurd : (forall (a) (-> String (! [exn] a))) (fn (s) (panic s)))
         (def h (fn (x s) (do (string-length s) ?absurd)))",
        "h",
    );
    let t = texts(&r[0]);
    assert!(!t.iter().any(|c| c.starts_with("(absurd ")), "{t:?}");
    assert!(t.contains(&"(await x)".to_string()), "{t:?}");
}

#[test]
fn an_unannotated_definition_is_not_its_own_candidate() {
    let r = reports("(def f (fn (n) (+ 1 ?)))", "f");
    let t = texts(&r[0]);
    assert!(!t.contains(&"(f n)".to_string()), "{t:?}");
    // An annotated one may recurse, where its row allows `div` (a row left out is inferred);
    // a type of its own keeps the other fills few enough that the recursion, last, shows.
    let r = reports("(data T (T Int)) (def f : (-> T T) (fn (n) ?))", "f");
    let t = texts(&r[0]);
    assert!(t.contains(&"(f n)".to_string()), "{t:?}");
    let r = reports(
        "(data T (T Int)) (def f : (-> T (! [div] T)) (fn (n) ?))",
        "f",
    );
    assert!(texts(&r[0]).contains(&"(f n)".to_string()), "{r:?}");
    // A pure one may not: the recursion has `div`.
    let r = reports(
        "(data T (T Int)) (def f : (-> T (! [] T)) (fn (n) ?h))",
        "f",
    );
    assert!(!texts(&r[0]).contains(&"(f n)".to_string()), "{r:?}");
}

fn int_fun() -> Scheme {
    Scheme::mono(Ty::fun(Ty::int(), Ty::int()))
}

#[test]
fn candidates_are_only_names_the_definition_can_use() {
    let mut env = test_env();
    for n in [
        "a.pub",
        "a.internal.secret",
        "a.pub#abc123",
        "lib.x.lib.y.dep",
    ] {
        env.globals.insert(n.to_string(), int_fun());
    }
    let forms = parse_program("(def f : (-> Int Int) (fn (n) (+ 0 ?)))").unwrap();
    let c = check_program(&env, &forms).unwrap();
    let t = texts(&c.defs[0].holes[0]);
    assert!(t.contains(&"(a.pub n)".to_string()), "{t:?}");
    for bad in ["a.internal.secret", "a.pub#abc123", "lib.x.lib.y.dep"] {
        assert!(!t.iter().any(|c| c.contains(bad)), "{bad} in {t:?}");
    }
    // `a`'s own code sees its internal names.
    let forms = parse_program("(def a.g : (-> Int Int) (fn (n) (+ 0 ?secret)))").unwrap();
    let c = check_program(&env, &forms).unwrap();
    let t = texts(&c.defs[0].holes[0]);
    assert!(t.contains(&"(a.internal.secret n)".to_string()), "{t:?}");
}

#[test]
fn candidates_stay_fast_in_a_big_environment() {
    let mut env = test_env();
    for i in 0..2000 {
        env.globals.insert(format!("m{}.f{i}", i % 40), int_fun());
        env.globals.insert(
            format!("m{}.s{i}", i % 40),
            Scheme::mono(Ty::fun(Ty::string(), Ty::string())),
        );
    }
    // A big batch makes a big variable store, which every trial copies.
    let mut src: String = (0..300)
        .map(|i| format!("(def g{i} (fn (x z) (let ((y (+ x {i}))) (if z (* y y) (- y 1)))))\n"))
        .collect();
    src.push_str(
        "(def f : (-> Int String Bool Float Int) \
           (fn (n s b r) (let ((m (* n 2)) (t (string-append s s))) \
             (+ (string-length ?a) (+ ?b ?)))))",
    );
    let forms = parse_program(&src).unwrap();
    let start = std::time::Instant::now();
    let c = check_program(&env, &forms).unwrap();
    let took = start.elapsed();
    let f = c.defs.iter().find(|d| d.name == "f").unwrap();
    assert_eq!(f.holes.len(), 3);
    assert!(f.holes.iter().all(|h| h.candidates.len() == 5));
    // The spec's limit is 2 s in a debug build; assert half of it, for a wide margin. (The
    // work per hole is bounded by `MAX_TRIALS`, checked in the crate's own tests.)
    assert!(took < std::time::Duration::from_millis(1000), "{took:?}");
}

#[test]
fn a_skolem_hole_takes_only_its_own_type() {
    let r = reports("(def f : (forall (a) (-> a Int a)) (fn (x n) ?))", "f");
    let t = texts(&r[0]);
    assert_eq!(t[0], "x", "{t:?}");
    assert!(!t.contains(&"n".to_string()), "{t:?}");
}

/// Each candidate of `src`'s only hole, written in its place, checks against `env`. Returns
/// how many there are.
fn assert_fills_check_in(env: &Env, src: &str) -> usize {
    let forms = parse_program(src).unwrap();
    let c = check_program(env, &forms).unwrap_or_else(|e| panic!("{e:#?}"));
    let holes: Vec<&HoleReport> = c.defs.iter().flat_map(|d| &d.holes).collect();
    assert_eq!(holes.len(), 1, "{src}");
    let h = holes[0];
    let token = match &h.name {
        Some(n) => format!("?{n}"),
        None => "?".to_string(),
    };
    let spans = hole_tokens(src, &token);
    assert!(!spans.is_empty(), "no `{token}` in {src}");
    // An anonymous hole is one occurrence; a named one is every occurrence.
    assert!(h.name.is_some() || spans.len() == 1, "{src}");
    for fill in texts(h) {
        let mut filled = src.to_string();
        for (start, end) in spans.iter().rev() {
            filled.replace_range(start..end, &fill);
        }
        assert!(hole_tokens(&filled, &token).is_empty(), "{filled}");
        let forms = parse_program(&filled).unwrap();
        if let Err(e) = check_program(env, &forms) {
            panic!("the fill `{fill}` fails:\n{filled}\n{e:#?}");
        }
    }
    h.candidates.len()
}

/// The byte ranges of the symbol `token` in `src`: whole symbols only (not inside `?hash` or
/// `sorted?`), and not inside strings or comments.
fn hole_tokens(src: &str, token: &str) -> Vec<(usize, usize)> {
    let bytes = src.as_bytes();
    let delim = |b: u8| b.is_ascii_whitespace() || matches!(b, b'(' | b')' | b'[' | b']');
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    i += if bytes[i] == b'\\' { 2 } else { 1 };
                }
                i += 1;
            }
            b';' => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b if delim(b) => i += 1,
            _ => {
                let start = i;
                while i < bytes.len() && !delim(bytes[i]) && bytes[i] != b'"' {
                    i += 1;
                }
                if &src[start..i] == token {
                    out.push((start, i));
                }
            }
        }
    }
    out
}

/// `assert_fills_check_in` in the test environment, for a hole with some candidates.
fn assert_fills_check(src: &str) {
    assert!(
        assert_fills_check_in(&test_env(), src) > 0,
        "no candidates in {src}"
    );
}

#[test]
fn recursive_fills_need_div() {
    let src = "(def f : (-> Int (! [] Int)) (fn (n) (+ 0 ?h)))";
    assert_fills_check(src);
    // A batch member that calls `f` would join its recursion too.
    let src = "(def g : (-> Int Int) (fn (x) (f x)))
               (def f : (-> Int (! [] Int)) (fn (n) (+ 0 ?h)))";
    let t = texts(&reports(src, "f")[0]);
    assert!(!t.contains(&"(g n)".to_string()), "{t:?}");
    assert_fills_check(src);
    // Where `div` is allowed, recursion is a fill.
    let src = "(data T (T Int))
               (def g : (-> T T) (fn (x) (f x)))
               (def f : (-> T (! [div] T)) (fn (n) ?g))";
    assert!(texts(&reports(src, "f")[0]).contains(&"(g n)".to_string()));
    assert_fills_check(src);
}

#[test]
fn recursive_fills_come_last() {
    // A fill that calls the definition (or a definition reaching it) may well loop: every fill
    // that doesn't comes first, exact or not.
    let src = "(def rigid : (forall (a) (-> a a)) (fn (acc) ?))";
    assert_eq!(texts(&reports(src, "rigid")[0]), ["acc", "(rigid acc)"]);
    assert_fills_check(src);
    let src = "(data T (T Int))
               (def g : (-> T T) (fn (x) (f x)))
               (def f : (-> T (! [div] T)) (fn (n) ?g))";
    assert_eq!(texts(&reports(src, "f")[0]), ["n", "(g n)", "(f n)"]);
    // A `letrec`-bound local in its own body: `(go n)` is exact, `n` and `x` narrow the
    // hole's type, and still come first.
    let src = "(def k (fn (x) (letrec ((go (fn (n) (if (eq x n) ?r (go n))))) (go x))))";
    let t = texts(&reports(src, "k")[0]);
    assert_eq!(t[..2], ["n", "x"], "{t:?}");
    assert!(!t.contains(&"(go n)".to_string()), "{t:?}");
    assert_fills_check(src);
    let src = "(data T (T Int))
               (def k : (-> T T) (fn (x) (letrec ((go : (-> T (! [div] T)) (fn (n) ?r))) (go x))))";
    assert_eq!(texts(&reports(src, "k")[0]), ["n", "x", "(go n)", "(k n)"]);
    assert_fills_check(src);
}

#[test]
fn a_non_value_globals_evaluation_effects_count() {
    let src = "(def g : (-> Int Int) (let ((c (ref 0))) (fn (x) (+ x 1))))
               (def f : (-> Int (! [] Int)) (fn (n) (+ 0 ?g)))";
    let t = texts(&reports(src, "f")[0]);
    assert!(!t.contains(&"(g n)".to_string()), "{t:?}");
    assert_fills_check(src);
    let src = "(def g : (-> Int Int) (let ((c (ref 0))) (fn (x) (+ x 1))))
               (def f : (-> Int (! [st] Int)) (fn (n) (+ 0 ?g)))";
    assert!(texts(&reports(src, "f")[0]).contains(&"(g n)".to_string()));
    assert_fills_check(src);
}

#[test]
fn reading_a_function_from_the_heap_needs_div() {
    let src = "(def f : (-> (Ref (-> Int Int)) (! [st] (-> Int Int))) (fn (r) ?h))";
    let t = texts(&reports(src, "f")[0]);
    assert!(!t.contains(&"(ref-get r)".to_string()), "{t:?}");
    let src = "(def f : (-> (Ref (-> Int Int)) (! [st div] (-> Int Int))) (fn (r) ?h))";
    assert!(texts(&reports(src, "f")[0]).contains(&"(ref-get r)".to_string()));
    assert_fills_check(src);
    // First-order data reads have no `div`.
    let src = "(def f : (-> (Ref Int) (! [st] Int)) (fn (r) ?h))";
    assert!(texts(&reports(src, "f")[0]).contains(&"(ref-get r)".to_string()));
    assert_fills_check(src);
}

#[test]
fn a_local_shadowing_a_heads_name_hides_it() {
    let src = "(def f : (-> Int Int Int) (fn (n hash) (+ 0 ?h)))";
    let t = texts(&reports(src, "f")[0]);
    assert!(!t.iter().any(|c| c.starts_with("(hash ")), "{t:?}");
    assert_fills_check(src);
}

#[test]
fn every_fill_checks() {
    for src in [
        "(def f : (-> Int String Int) (fn (n s) (+ 1 ?)))",
        "(def len2 : (-> String Int) (fn (s) (string-length s)))
         (def f : (-> String Int) (fn (s) ?))",
        "(def g : (-> String (! [io exn] Unit)) (fn (s) ?))",
        "(def f (fn (x s) (do (string-length s) ?)))",
        "(def f : (forall (a) (-> a Int a)) (fn (x n) ?))",
        "(def f : (-> Int (! [] Int)) (fn (n) (let ((k (fn (y) (* y 2)))) (+ 0 ?h))))",
    ] {
        assert_fills_check(src);
    }
    // Each with what must (`+`) or must not (`-`) be offered.
    for (src, check) in [
        // A hole in a let- or letrec-bound function: its parameter's type and its latent row
        // are generalized afterwards, so a fill may not narrow them.
        (
            "(def ig : (-> Unit Int) (fn (u) 0))
             (def a : (-> String (! [] Int)) (fn (s) (let ((go (fn (n) (ig ?h)))) (go s))))",
            "-n",
        ),
        (
            "(def a : (-> Int (! [] Int)) (fn (m) (let ((go (fn (n) (+ 0 ?h)))) (go m))))",
            "-n",
        ),
        (
            "(def a : (-> Int (! [] Int)) (fn (m) (let ((go (fn (n) (+ 0 ?h)))) (go m))))",
            "+m",
        ),
        (
            "(def a : (-> Int (! [] Int)) (fn (m) (letrec ((go (fn (n) (+ 0 ?h)))) (go m))))",
            "-(a n)",
        ),
        (
            "(def a : (-> Int (! [] Int)) (fn (m) (letrec ((go (fn (n) (+ 0 ?h)))) (go m))))",
            "+m",
        ),
        // A spawned thunk's row is linked to the call's (H23).
        (
            "(def f : (-> Scope String (! [exn async] (Task Unit))) (fn (sc s) (spawn (fn () ?h) sc)))",
            "-(print s)",
        ),
    ] {
        // Some may have no fill left at all.
        assert_fills_check_in(&test_env(), src);
        let r = checked(src);
        let t = texts(&r.defs.last().unwrap().holes[0]);
        let (want, fill) = check.split_at(1);
        assert_eq!(
            want == "+",
            t.contains(&fill.to_string()),
            "{check} in {t:?}\n{src}"
        );
    }
}

#[test]
fn local_functions_are_applied_to_locals() {
    let src = "(def f : (-> (-> Int Int) Int Int) (fn (k n) (+ 0 ?)))";
    let t = texts(&reports(src, "f")[0]);
    // After the plain local, before builtins applied to it.
    assert_eq!(t[..2], ["n".to_string(), "(k n)".to_string()], "{t:?}");
    assert_fills_check(src);
    // A letrec-bound one, in the letrec's body: calling it is no recursion, so no `div`.
    for src in [
        "(def f : (-> Int (! [] Int)) (fn (m) (letrec ((go (fn (n) (+ 0 n)))) (+ 0 ?h))))",
        "(def f : (-> Int (! [] Int)) (fn (n) (letrec ((go (fn (y) y))) (+ 0 ?go))))",
    ] {
        let t = texts(&reports(src, "f")[0]);
        assert!(t.iter().any(|c| c.starts_with("(go ")), "{t:?}");
        assert_fills_check(src);
    }
}

const GADT: &str = "(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))))";

#[test]
fn a_named_hole_in_a_refining_arm() {
    let src = format!(
        "{GADT}
         (def f : (forall (t) (-> (Expr t) Int t))
           (fn (e m) (match e ((Lit n) (+ 0 ?h)) ((BoolE b) b))))"
    );
    let r = reports(&src, "f");
    assert_eq!(r[0].expected, "Int");
    assert_fills_check(&src);
    // Anonymous, as before.
    let src = src.replace("?h", "?");
    assert_eq!(reports(&src, "f")[0].expected, "Int");
}

#[test]
fn a_spawned_thunk_may_do_what_the_call_may() {
    let printers = |src: &str| {
        let t = texts(&checked(src).defs[0].holes[0]);
        t.iter().any(|c| PRINTERS.contains(&c.as_str()))
    };
    // The call's row allows io: the thunk may print.
    let src = "(def f : (-> Scope String (! [io exn async] (Task Unit))) (fn (sc s) (spawn (fn () ?h) sc)))";
    assert!(printers(src), "{src}");
    assert_fills_check(src);
    // It doesn't: no printer.
    let src =
        "(def f : (-> Scope String (! [exn async] (Task Unit))) (fn (sc s) (spawn (fn () ?h) sc)))";
    assert!(!printers(src), "{src}");
    // Unannotated, the row is open (the hole is made a Unit, or exact fills crowd the printers out).
    let src = "(def b (fn (sc s) (spawn (fn () (the Unit ?println)) sc)))";
    assert!(printers(src), "{src}");
    assert_fills_check(src);
}

#[test]
fn a_let_in_a_refining_arm_does_not_generalize_a_named_hole() {
    // `z` would be `(forall (a) (-> a h))` if `?h` were generalized, and `(z 1)` both a String
    // and an Int; one `?h` can't be both.
    for body in [
        "(+ (match e ((Lit n) (let ((z (fn (q) ?h))) (do (string-length (z 1)) (+ 1 (z 2))))) ((BoolE b) 0)) ?h)",
        "(match e ((Lit n) (let ((z (fn (q) ?h))) (do (string-length (z 1)) (+ ?h (z 2))))) ((BoolE b) 0))",
    ] {
        let src = format!("{GADT} (def f : (forall (t) (-> (Expr t) Int)) (fn (e) {body}))");
        let forms = parse_program(&src).unwrap();
        let errs = check_program(&test_env(), &forms).unwrap_err();
        assert_eq!(errs[0].code, "type.mismatch", "{errs:#?}");
    }
}

#[test]
fn a_named_hole_leaving_a_refining_arm_is_shared_outside_it() {
    // `?h` is first met in the arm, then used outside it under the `let`.
    let src = format!(
        "{GADT}
         (def f : (forall (t) (-> (Expr t) Int))
           (fn (e) (let ((z (the Int (match e ((Lit n) ?h) ((BoolE b) 0))))) (+ z ?h))))"
    );
    let r = reports(&src, "f");
    assert_eq!(r[0].expected, "Int");
    assert_eq!(r[0].paths.len(), 2);
    assert_fills_check(&src);
}

#[test]
fn a_named_holes_fills_use_locals_in_scope_at_every_occurrence() {
    let src = "(def f : (-> Int Int) (fn (x) (+ ?h (let ((y 1)) ?h))))";
    let t = texts(&reports(src, "f")[0]);
    assert!(t.contains(&"x".to_string()), "{t:?}");
    assert!(!t.iter().any(|c| c == "y" || c.contains(" y")), "{t:?}");
    assert_fills_check(src);
    // The same name, bound differently at the two occurrences: neither binding is offered.
    let src = "(def f : (-> Int Int) (fn (x) (+ ?h (let ((x 1)) ?h))))";
    let t = texts(&reports(src, "f")[0]);
    assert!(!t.iter().any(|c| c == "x" || c.contains(" x")), "{t:?}");
}
