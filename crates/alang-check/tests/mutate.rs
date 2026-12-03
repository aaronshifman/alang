use alang_check::mutate::{Mutant, mutants};
use alang_store::Codebase;
use alang_syntax::{DefDecl, TopLevel, parse_program};
use alang_types::Env;

/// The checker environment after defining `src`, and its last definition.
fn setup(src: &str) -> (Env, DefDecl) {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap();
    let def = parse_program(src)
        .unwrap()
        .into_iter()
        .rev()
        .find_map(|f| match f {
            TopLevel::Def(d) => Some(d),
            TopLevel::Data(_) | TopLevel::Effect(_) => None,
        })
        .unwrap();
    (c.env().unwrap(), def)
}

fn lines(ms: &[Mutant]) -> Vec<String> {
    ms.iter()
        .map(|m| format!("{} {} {}", m.operator, m.path, m.to))
        .collect()
}

const MAX: &str = "4611686018427387903";
const MIN: &str = "-4611686018427387904";

#[test]
fn literal_if_and_comparison_operators_in_order() {
    let (env, d) = setup("(def f (fn (x) (if (< x 3) 1 2)))");
    let ms = mutants(&env, &d);
    let want: Vec<String> = [
        "if.swap f/body/fn-body (if (< x 3) 2 1)",
        "if.const f/body/fn-body (if true 1 2)",
        "if.const f/body/fn-body (if false 1 2)",
        "cmp.swap f/body/fn-body/cond (<= x 3)",
        "app.swap f/body/fn-body/cond (< 3 x)",
        "lit.int f/body/fn-body/cond/arg[1] 0",
        "lit.int f/body/fn-body/cond/arg[1] 4",
        "lit.int f/body/fn-body/cond/arg[1] 2",
        &format!("lit.int f/body/fn-body/cond/arg[1] {MAX}"),
        &format!("lit.int f/body/fn-body/cond/arg[1] {MIN}"),
        "lit.int f/body/fn-body/then 0",
        "lit.int f/body/fn-body/then 2",
        &format!("lit.int f/body/fn-body/then {MAX}"),
        &format!("lit.int f/body/fn-body/then {MIN}"),
        "lit.int f/body/fn-body/else 0",
        "lit.int f/body/fn-body/else 3",
        "lit.int f/body/fn-body/else 1",
        &format!("lit.int f/body/fn-body/else {MAX}"),
        &format!("lit.int f/body/fn-body/else {MIN}"),
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    assert_eq!(lines(&ms), want);
    assert_eq!(
        TopLevel::Def(ms[0].def.clone()).to_sexpr().to_string(),
        "(def f (fn (x) (if (< x 3) 2 1)))"
    );
    assert_eq!(ms[0].from, "(if (< x 3) 1 2)");
}

#[test]
fn match_constructor_and_variable_operators() {
    let (env, d) = setup(
        "(data (List a) (Nil) (Cons a (List a)))\n\
         (def g (fn (xs y) (match xs ((Nil) (Nil)) ((Cons x r) (Cons y r)))))",
    );
    let want: Vec<String> = [
        "arm.body g/body/fn-body (match xs ((Nil) (Cons y r)) ((Cons x r) (Cons y r)))",
        "arm.body g/body/fn-body (match xs ((Nil) (Nil)) ((Cons x r) (Nil)))",
        "var.replace g/body/fn-body/scrutinee y",
        // `ctor.nullary` at arm[1]/rhs would give `(Nil)` there: the same definition as the
        // second `arm.body`, so it is dropped as a duplicate.
        "var.replace g/body/fn-body/arm[1]/rhs/arg[0] xs",
        "var.replace g/body/fn-body/arm[1]/rhs/arg[0] x",
        "var.replace g/body/fn-body/arm[1]/rhs/arg[0] r",
        "var.replace g/body/fn-body/arm[1]/rhs/arg[1] xs",
        "var.replace g/body/fn-body/arm[1]/rhs/arg[1] y",
        "var.replace g/body/fn-body/arm[1]/rhs/arg[1] x",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    assert_eq!(lines(&mutants(&env, &d)), want);
    let (env, d) = setup(
        "(data (List a) (Nil) (Cons a (List a)))\n\
         (def one (fn (y) (Cons y (Nil))))",
    );
    assert_eq!(
        lines(&mutants(&env, &d)),
        ["ctor.nullary one/body/fn-body (Nil)"]
    );
}

#[test]
fn boolean_string_arithmetic_and_not_operators() {
    let (env, d) = setup("(def h (fn (a b) (if (not (eq a b)) (+ a b) (- a b))))");
    let ls = lines(&mutants(&env, &d));
    for want in [
        "arith.swap h/body/fn-body/then (- a b)",
        "arith.swap h/body/fn-body/else (+ a b)",
        "app.swap h/body/fn-body/else (- b a)",
    ] {
        assert!(ls.contains(&want.to_string()), "{want} not in {ls:#?}");
    }
    // A `not` directly under `if` is not dropped: `if.swap` already gives that behaviour. And
    // the commutative `+` and `eq` get no `app.swap`.
    assert!(!ls.iter().any(|l| l.starts_with("not.")), "{ls:#?}");
    assert!(
        !ls.contains(&"app.swap h/body/fn-body/then (+ b a)".to_string()),
        "{ls:#?}"
    );
    assert!(
        !ls.contains(&"app.swap h/body/fn-body/cond/arg[0] (eq b a)".to_string()),
        "{ls:#?}"
    );
    // Elsewhere, `not` is dropped.
    let (env, d) = setup("(def k (fn (a) (not a)))");
    assert_eq!(lines(&mutants(&env, &d)), ["not.drop k/body/fn-body a"]);
    let (env, d) = setup("(def s (fn (b) (if b \"x\" \"\")))");
    let ls = lines(&mutants(&env, &d));
    assert!(
        ls.contains(&"lit.string s/body/fn-body/then \"\"".to_string()),
        "{ls:#?}"
    );
    assert!(
        !ls.iter()
            .any(|l| l.starts_with("lit.string s/body/fn-body/else"))
    );
    // A Bytes literal mutates to `#x""` and to its first byte XOR-ed with 1; the empty one not at
    // all.
    let (env, d) = setup("(def f (fn (x) (if x #x\"10ff\" #x\"\")))");
    let ls = lines(&mutants(&env, &d));
    for want in [
        "lit.bytes f/body/fn-body/then #x\"\"",
        "lit.bytes f/body/fn-body/then #x\"11ff\"",
    ] {
        assert!(ls.contains(&want.to_string()), "{want} not in {ls:#?}");
    }
    assert!(
        !ls.iter()
            .any(|l| l.starts_with("lit.bytes f/body/fn-body/else")),
        "{ls:#?}"
    );
    assert_eq!(
        ls.iter().filter(|l| l.starts_with("lit.bytes ")).count(),
        2,
        "{ls:#?}"
    );
    let (env, d) = setup("(def t true)");
    assert_eq!(lines(&mutants(&env, &d)), ["lit.bool t/body false"]);
}

#[test]
fn quoted_code_is_not_mutated() {
    let (env, d) = setup("(def q (quote (+ 1 2)))");
    assert!(mutants(&env, &d).is_empty());
    let (env, d) = setup("(def q2 (fn (x) (quote (+ (splice x) 1))))");
    assert!(mutants(&env, &d).is_empty());
}

fn with_op<'a>(ls: &'a [String], op: &str) -> Vec<&'a String> {
    ls.iter()
        .filter(|l| l.starts_with(&format!("{op} ")))
        .collect()
}

#[test]
fn locals_shadowing_builtins_block_their_operators() {
    let (env, d) =
        setup("(def p (fn (< + not) (let ((a (< 1 2)) (b (+ 3 4)) (c (not a))) (if c b 0))))");
    let ls = lines(&mutants(&env, &d));
    assert!(with_op(&ls, "cmp.swap").is_empty(), "{ls:#?}");
    assert!(with_op(&ls, "arith.swap").is_empty(), "{ls:#?}");
    assert!(with_op(&ls, "not.drop").is_empty(), "{ls:#?}");
    // A local `+` is not known to commute, so its arguments may be swapped.
    assert!(
        ls.contains(&"app.swap p/body/fn-body/bind[1] (+ 4 3)".to_string()),
        "{ls:#?}"
    );
}

#[test]
fn underscore_binders_are_never_replacement_targets() {
    let (env, d) = setup("(def w (fn (x _) (let ((_ x) (y x)) y)))");
    let ls = lines(&mutants(&env, &d));
    assert_eq!(
        with_op(&ls, "var.replace"),
        ["var.replace w/body/fn-body/let-body x"]
    );
}

#[test]
fn let_scope_is_sequential() {
    let (env, d) = setup("(def l (fn (a) (let ((b a) (c a)) c)))");
    let ls = lines(&mutants(&env, &d));
    assert_eq!(
        with_op(&ls, "var.replace"),
        [
            "var.replace l/body/fn-body/bind[1] b",
            "var.replace l/body/fn-body/let-body a",
            "var.replace l/body/fn-body/let-body b",
        ]
    );
}

#[test]
fn int_literals_at_the_bounds_have_no_duplicates() {
    let max_less = (alang_syntax::INT_MAX - 1).to_string();
    let min_more = (alang_syntax::INT_MIN + 1).to_string();
    let (env, d) = setup(&format!("(def m {MAX})"));
    assert_eq!(
        lines(&mutants(&env, &d)),
        [
            "lit.int m/body 0".to_string(),
            format!("lit.int m/body {max_less}"),
            format!("lit.int m/body {MIN}"),
        ]
    );
    let (env, d) = setup(&format!("(def n {MIN})"));
    assert_eq!(
        lines(&mutants(&env, &d)),
        [
            "lit.int n/body 0".to_string(),
            format!("lit.int n/body {min_more}"),
            format!("lit.int n/body {MAX}"),
        ]
    );
}

#[test]
fn equal_branches_and_duplicate_definitions_are_dropped() {
    let (env, d) = setup("(def e (fn (c) (if c 1 1)))");
    let ls = lines(&mutants(&env, &d));
    assert!(with_op(&ls, "if.swap").is_empty(), "{ls:#?}");
    // `(if true 1 2)`: `lit.bool` on the condition gives the same definition as `if.const`,
    // which comes first.
    let (env, d) = setup("(def e2 (if true 1 2))");
    let ls = lines(&mutants(&env, &d));
    assert_eq!(
        with_op(&ls, "if.const"),
        ["if.const e2/body (if false 1 2)"]
    );
    assert!(with_op(&ls, "lit.bool").is_empty(), "{ls:#?}");
}

#[test]
fn every_mutant_prints_and_parses_back() {
    for src in [
        "(def f (fn (x) (if (< x 3) 1 2)))",
        "(data (List a) (Nil) (Cons a (List a)))\n\
         (def g (fn (xs y) (match xs ((Nil) (Nil)) ((Cons x r) (Cons y r)))))",
        "(def h (fn (a b) (if (not (eq a b)) (+ a b) (- a b))))",
        "(def l (fn (a) (let ((b a) (c (not true))) (if c b \"s\"))))",
    ] {
        let (env, d) = setup(src);
        let ms = mutants(&env, &d);
        assert!(!ms.is_empty(), "{src}");
        for m in ms {
            let printed = TopLevel::Def(m.def.clone()).to_sexpr().to_string();
            let back = parse_program(&printed).unwrap();
            assert_eq!(back, [TopLevel::Def(m.def)], "{printed}");
        }
    }
}

/// `children` and `child_mut` agree over a `letrec`: each mutant lands at the member value or
/// body its path names, with every member in scope there. Built without a codebase: none of
/// these operators consult the environment.
#[test]
fn letrec_mutants_land_where_their_paths_say() {
    let src = "(def r (fn (a) (letrec ((f (fn (x) (if x 1 2))) (g (fn (y) (f y)))) (g true))))";
    let TopLevel::Def(d) = parse_program(src).unwrap().remove(0) else {
        panic!("a def")
    };
    let ms = mutants(&Env::new(), &d);
    let find = |op: &str, path: &str, to: &str| {
        let m = ms
            .iter()
            .find(|m| m.operator == op && m.path == path && m.to == to)
            .unwrap_or_else(|| panic!("no {op} {path} {to} in {:#?}", lines(&ms)));
        TopLevel::Def(m.def.clone()).to_sexpr().to_string()
    };
    let at = "r/body/fn-body";
    assert_eq!(
        find("if.swap", &format!("{at}/bind[0]/fn-body"), "(if x 2 1)"),
        "(def r (fn (a) (letrec ((f (fn (x) (if x 2 1))) (g (fn (y) (f y)))) (g true))))"
    );
    // `g` is in scope in `f`'s value although it is bound after it.
    assert_eq!(
        find("var.replace", &format!("{at}/bind[0]/fn-body/cond"), "g"),
        "(def r (fn (a) (letrec ((f (fn (x) (if g 1 2))) (g (fn (y) (f y)))) (g true))))"
    );
    assert_eq!(
        find("var.replace", &format!("{at}/bind[1]/fn-body/head"), "a"),
        "(def r (fn (a) (letrec ((f (fn (x) (if x 1 2))) (g (fn (y) (a y)))) (g true))))"
    );
    assert_eq!(
        find("lit.bool", &format!("{at}/let-body/arg[0]"), "false"),
        "(def r (fn (a) (letrec ((f (fn (x) (if x 1 2))) (g (fn (y) (f y)))) (g false))))"
    );
    assert_eq!(
        find("var.replace", &format!("{at}/let-body/head"), "f"),
        "(def r (fn (a) (letrec ((f (fn (x) (if x 1 2))) (g (fn (y) (f y)))) (f true))))"
    );
    // The members' own parameters are not in scope in the body.
    assert!(
        !ms.iter()
            .any(|m| m.path.starts_with(&format!("{at}/let-body")) && (m.to == "x" || m.to == "y"))
    );
}

/// A defined (type-checked) letrec: mutants reach inside member bodies, at `bind[i]/fn-body`
/// paths; `var.replace` there may pick a group name or a captured outer local, never a
/// sibling's own parameter; and every mutant prints and parses back.
#[test]
fn a_defined_letrec_is_mutated_inside_its_members() {
    let src = "(data (List a) (Nil) (Cons a (List a)))\n\
               (def sumk (fn (k xs) (letrec ((go (fn (ys) (match ys ((Nil) k) ((Cons y r) (+ y (go r))))))\n\
                                             (top (fn (zs) (if (eq k 0) 0 (go zs)))))\n\
                                      (top xs))))";
    let (env, d) = setup(src);
    let ms = mutants(&env, &d);
    let ls = lines(&ms);
    let at = "sumk/body/fn-body";
    for want in [
        format!("var.replace {at}/bind[0]/fn-body/arm[0]/rhs ys"),
        format!("arith.swap {at}/bind[0]/fn-body/arm[1]/rhs (- y (go r))"),
        format!("lit.int {at}/bind[1]/fn-body/cond/arg[1] 1"),
        format!("if.swap {at}/bind[1]/fn-body (if (eq k 0) (go zs) 0)"),
        // A captured outer local and the group's names, as replacements inside a member.
        format!("var.replace {at}/bind[0]/fn-body/arm[1]/rhs/arg[0] k"),
        format!("var.replace {at}/bind[1]/fn-body/else/head top"),
        format!("var.replace {at}/bind[0]/fn-body/arm[1]/rhs/arg[1]/arg[0] go"),
        format!("var.replace {at}/let-body/head go"),
    ] {
        assert!(ls.contains(&want), "no {want} in {ls:#?}");
    }
    // One member's parameter is never offered in the other, nor in the body; a match binder
    // only in its own arm.
    assert!(
        !ms.iter().any(
            |m| (m.path.contains("/bind[1]/") || m.path.contains("/let-body"))
                && ["ys", "y", "r"].contains(&m.to.as_str())
        ),
        "{ls:#?}"
    );
    // Nor the other way: `top`'s `zs` (a list, as `ys` is) is never offered in `go`.
    assert!(
        !ms.iter()
            .any(|m| m.path.contains("/bind[0]/") && m.to == "zs"),
        "{ls:#?}"
    );
    assert!(
        !ms.iter()
            .any(|m| m.path.contains("/arm[0]/") && ["y", "r"].contains(&m.to.as_str())),
        "{ls:#?}"
    );
    for m in ms {
        let printed = TopLevel::Def(m.def.clone()).to_sexpr().to_string();
        let back = parse_program(&printed).unwrap();
        assert_eq!(back, [TopLevel::Def(m.def)], "{printed}");
    }
}
