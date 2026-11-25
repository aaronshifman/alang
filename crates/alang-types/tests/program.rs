#![allow(clippy::result_large_err)]

use alang_syntax::parse_program;
use alang_types::*;

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n";

fn run(env: &Env, src: &str) -> Result<Checked, Vec<(String, String)>> {
    check_program(env, &parse_program(src).unwrap()).map_err(|ds| {
        let mut v: Vec<(String, String)> = ds
            .into_iter()
            .map(|d| (d.code, d.path.unwrap_or_default()))
            .collect();
        v.sort();
        v
    })
}

fn types(src: &str) -> Vec<(String, String)> {
    let checked = run(&Env::new(), src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    checked
        .defs
        .iter()
        .map(|d| (d.name.clone(), type_text(&d.scheme.to_surface())))
        .collect()
}

fn errors(src: &str) -> Vec<(String, String)> {
    run(&Env::new(), src)
        .err()
        .unwrap_or_else(|| panic!("{src}: expected errors"))
}

fn pairs(v: &[(&str, &str)]) -> Vec<(String, String)> {
    v.iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect()
}

#[test]
fn recursive_definitions() {
    let src = format!(
        "{LIST}(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))\n\
         (def map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons (f x) (map f r))))))"
    );
    assert_eq!(
        types(&src),
        pairs(&[
            ("length", "(forall (a) (-> (List a) Int))"),
            (
                "map",
                "(forall (a b e) (-> (-> a (! e b)) (List a) (! e (List b))))"
            ),
        ])
    );
}

#[test]
fn mutual_recursion_and_source_order() {
    assert_eq!(
        types(
            "(def even? (fn (n) (if (eq n 0) true (odd? (- n 1)))))\n\
             (def odd? (fn (n) (if (eq n 0) false (even? (- n 1)))))"
        ),
        pairs(&[
            ("even?", "(-> Int (! [div] Bool))"),
            ("odd?", "(-> Int (! [div] Bool))")
        ])
    );
    assert_eq!(
        types("(def a (b 1))\n(def b (fn (x) x))"),
        pairs(&[("a", "Int"), ("b", "(forall (a) (-> a a))")])
    );
}

#[test]
fn annotations_and_scoped_type_variables() {
    assert_eq!(
        types(
            "(def id : (forall (a) (-> a a)) (fn (x) x))\n\
             (def use (id 1))\n\
             (def f : (forall (a) (-> a a)) (fn (x) (the a x)))"
        ),
        pairs(&[
            ("id", "(forall (a) (-> a a))"),
            ("use", "Int"),
            ("f", "(forall (a) (-> a a))"),
        ])
    );
}

#[test]
fn first_order_flows_through_annotations_by_fixpoint() {
    let checked = run(
        &Env::new(),
        "(def same : (forall (a) (-> a a Bool)) (fn (x y) (eq x y)))\n\
         (def wrap (fn (z) (same z z)))",
    )
    .unwrap();
    let flags: Vec<(String, bool)> = checked
        .defs
        .iter()
        .map(|d| (d.name.clone(), d.scheme.vars[0].first_order))
        .collect();
    assert_eq!(flags, vec![("same".into(), true), ("wrap".into(), true)]);
    assert_eq!(
        errors(
            "(def same : (forall (a) (-> a a Bool)) (fn (x y) (eq x y)))\n\
             (def bad (same (fn (x) x) (fn (x) x)))"
        ),
        pairs(&[("type.not_first_order", "bad/body/head")])
    );
}

#[test]
fn value_restriction_at_top_level() {
    assert_eq!(
        errors(&format!("{LIST}(def r (ref (Nil)))")),
        pairs(&[("type.value_restriction", "r")])
    );
    assert_eq!(
        errors(&format!(
            "{LIST}(def r : (forall (a) (Ref (List a))) (ref (Nil)))"
        )),
        pairs(&[("type.value_restriction", "r/type")])
    );
    assert_eq!(types("(def r (ref 1))"), pairs(&[("r", "(Ref Int)")]));
}

#[test]
fn definition_name_errors() {
    assert_eq!(
        errors("(def a 1)\n(def a 2)"),
        pairs(&[("resolve.duplicate_def", "a")])
    );
    assert_eq!(errors("(def + 1)"), pairs(&[("resolve.builtin_name", "+")]));
    let first = run(&Env::new(), "(def a 1)").unwrap();
    assert_eq!(
        run(&first.env, "(def a 2)").err().unwrap(),
        pairs(&[("resolve.duplicate_def", "a")])
    );
}

#[test]
fn failures_do_not_cascade_into_dependents() {
    assert_eq!(
        errors("(def bad (+ 1 true))\n(def user (fn (x) (bad x)))"),
        pairs(&[("type.mismatch", "bad/body/arg[1]")])
    );
}

#[test]
fn errors_from_every_failing_definition_are_reported() {
    assert_eq!(
        errors(
            "(def h : (forall (a) (-> a Int)) (fn (x) x))\n\
             (def g (fn (x) (the a x)))\n\
             (def ok 1)"
        ),
        pairs(&[
            ("type.mismatch", "h/body/fn-body"),
            ("type.unbound_type_var", "g/body/fn-body/ann"),
        ])
    );
}

#[test]
fn later_batches_see_earlier_definitions_and_types() {
    let first = run(&Env::new(), &format!("{LIST}(def one (Cons 1 (Nil)))")).unwrap();
    let second = run(&first.env, "(def two (Cons 2 one))").unwrap();
    assert_eq!(type_text(&second.defs[0].scheme.to_surface()), "(List Int)");
    assert!(second.env.globals.contains_key("one") && second.env.globals.contains_key("two"));
}

#[test]
fn checked_core_and_tyvars() {
    let checked = run(&Env::new(), "(def k (fn (x y) x))").unwrap();
    let d = &checked.defs[0];
    assert_eq!(d.tyvars.len(), 2);
    assert_eq!(
        d.body,
        Core::Lam {
            param: 0,
            param_ty: Ty::Gen(0),
            body: Box::new(Core::Lam {
                param: 1,
                param_ty: Ty::Gen(1),
                body: Box::new(Core::Local {
                    id: 0,
                    inst: vec![]
                }),
            }),
        }
    );
}

#[test]
fn data_only_programs_extend_the_environment() {
    let checked = run(&Env::new(), LIST).unwrap();
    assert!(checked.defs.is_empty());
    assert!(checked.env.ctor("Cons").is_some());
}

const SCC_FO: &str = "(def same : (forall (a) (-> a a Bool)) (fn (x y) (eq x y)))\n\
    (def f (fn (x) (g x)))\n\
    (def g (fn (y) (if (same y y) y (f y))))\n";

#[test]
fn first_order_reaches_every_member_of_an_scc() {
    assert_eq!(
        errors(&format!("{SCC_FO}(def bad (fn (u) (f (fn (z) (+ z 1)))))")),
        pairs(&[("type.not_first_order", "bad/body/fn-body/head")])
    );
    let first = run(&Env::new(), SCC_FO).unwrap();
    for d in &first.defs {
        assert!(d.scheme.vars[0].first_order, "{}", d.name);
    }
    assert_eq!(
        run(&first.env, "(def bad2 (f (fn (z) z)))")
            .err()
            .unwrap()
            .iter()
            .map(|(c, _)| c.as_str())
            .collect::<Vec<_>>(),
        vec!["type.not_first_order"]
    );
}

#[test]
fn failed_dependencies_do_not_cascade() {
    assert_eq!(
        errors("(def bad (+ 1 true))\n(def user (bad 1))"),
        pairs(&[("type.mismatch", "bad/body/arg[1]")])
    );
    let e = errors("(def bad : Foo 1)\n(def user (bad 1))");
    assert_eq!(e.len(), 1, "{e:?}");
    assert!(e[0].0.contains("unknown"), "{e:?}");
    assert_eq!(
        errors(
            "(def h : (forall (a) (-> a a Bool)) (fn (x y) (if (eq x y) (+ 1 true) true)))\n\
             (def u (h (fn (z) z) (fn (z) z)))"
        ),
        pairs(&[("type.mismatch", "h/body/fn-body/then/arg[1]")])
    );
}
