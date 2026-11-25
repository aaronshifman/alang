#![allow(clippy::result_large_err)]

use alang_syntax::{AstPath, parse_program, parse_type};
use alang_types::*;

const ASK: &str = "(effect Ask (ask : (-> Int)))\n";
const H: &str = "(data (Handler e) (H (-> Int (! e Int))))\n";

fn run(src: &str) -> Result<Checked, Vec<(String, String)>> {
    check_program(&Env::new(), &parse_program(src).unwrap()).map_err(|ds| {
        let mut v: Vec<(String, String)> = ds
            .into_iter()
            .map(|d| (d.code, d.path.unwrap_or_default()))
            .collect();
        v.sort();
        v
    })
}

fn types(src: &str) -> Vec<(String, String)> {
    run(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .defs
        .iter()
        .map(|d| (d.name.clone(), type_text(&d.scheme.to_surface())))
        .collect()
}

fn errors(src: &str) -> Vec<(String, String)> {
    run(src)
        .err()
        .unwrap_or_else(|| panic!("{src}: expected errors"))
}

fn pairs(v: &[(&str, &str)]) -> Vec<(String, String)> {
    v.iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect()
}

#[test]
fn a_parameter_used_as_a_row_is_a_row_parameter() {
    assert_eq!(
        types(&format!(
            "{ASK}{H}(def mk (fn () (H (fn (x) (+ x (ask))))))\n\
             (def call (fn (h n) (match h ((H f) (f n)))))"
        )),
        pairs(&[
            ("mk", "(forall (e) (-> Unit (Handler [Ask | e])))"),
            ("call", "(forall (e) (-> (Handler e) Int (! e Int)))"),
        ])
    );
}

#[test]
fn row_arguments_in_annotations() {
    assert_eq!(
        types(&format!(
            "{ASK}{H}(def h : (Handler [Ask]) (H (fn (x) (ask))))\n\
             (def p : (Handler []) (H (fn (x) x)))"
        )),
        pairs(&[("h", "(Handler [Ask])"), ("p", "(Handler [])")])
    );
    assert_eq!(
        errors(&format!("{H}(def p : (Handler Int) (H (fn (x) x)))")),
        pairs(&[("type.kind_mismatch", "p/type/arg[0]")])
    );
    assert_eq!(
        errors("(data (Box a) (B a))\n(def b : (Box []) (B 1))"),
        pairs(&[("type.kind_mismatch", "b/type/arg[0]")])
    );
}

#[test]
fn a_parameter_used_both_ways_is_a_kind_mismatch() {
    assert_eq!(
        errors("(data (Bad e) (B e (-> Int (! e Int))))"),
        pairs(&[("type.kind_mismatch", "Bad/ctor[0]/field[1]/result/row")])
    );
}

#[test]
fn row_kinds_flow_through_other_data_types_of_the_batch() {
    assert_eq!(
        types(&format!(
            "{H}(data (Pair2 e) (P2 (Handler e) (Handler e)))\n\
             (def f (fn (p) (match p ((P2 a b) a))))"
        )),
        pairs(&[("f", "(forall (e) (-> (Pair2 e) (Handler e)))")])
    );
}

#[test]
fn a_user_effect_in_a_rowless_field_suggests_a_row_parameter() {
    let src = format!("{ASK}(data Cb (Cb (-> Int Int)))\n(def c (Cb (fn (x) (ask))))");
    let ds = check_program(&Env::new(), &parse_program(&src).unwrap()).unwrap_err();
    assert_eq!(ds[0].code, "type.effect_mismatch");
    assert!(
        ds[0]
            .hint
            .as_deref()
            .unwrap_or("")
            .contains("add a row parameter"),
        "{:?}",
        ds[0]
    );
}

#[test]
fn gadt_constructors_cannot_use_row_parameters() {
    assert_eq!(
        errors("(data (G e) (Mk : (-> (-> Int (! e Int)) (G e))))")[0].0,
        "type.kind_mismatch"
    );
}

#[test]
fn row_parameter_types_are_not_first_order() {
    assert_eq!(
        errors(&format!(
            "{H}(def f (fn (h) (eq h h)))\n(def g (f (H (fn (x) x))))"
        ))[0]
            .0,
        "type.not_first_order"
    );
}

#[test]
fn printed_types_with_row_arguments_check_as_annotations() {
    assert_eq!(
        types(&format!(
            "{ASK}{H}(def call : (forall (e) (-> (Handler e) Int (! e Int)))\n\
             (fn (h n) (match h ((H f) (f n)))))\n\
             (def wrap : (forall (e) (-> (Handler [Ask | e]) (Handler [Ask | e]))) (fn (h) h))"
        )),
        pairs(&[
            ("call", "(forall (e) (-> (Handler e) Int (! e Int)))"),
            (
                "wrap",
                "(forall (e) (-> (Handler [Ask | e]) (Handler [Ask | e])))"
            ),
        ])
    );
}

#[test]
fn row_kinds_reach_data_types_checked_after_an_effect() {
    // `Handler` is checked before `Ask` (which uses it), and `W` after: `W` learns that
    // `Handler`'s parameter is a row from the environment.
    assert_eq!(
        types(&format!(
            "{H}(effect Ask (ask : (-> (Handler []) Int)))\n\
             (data (W e) (W (Handler e) (-> Int (! [Ask] Int))))\n\
             (def f (fn (w) (match w ((W h g) h))))"
        )),
        pairs(&[("f", "(forall (e) (-> (W e) (Handler e)))")])
    );
}

#[test]
fn a_type_parameter_given_a_row_is_a_kind_mismatch_in_fields() {
    assert_eq!(
        errors(&format!("{H}(data (U a) (U (Handler Int) a))")),
        pairs(&[("type.kind_mismatch", "U/ctor[0]/field[0]/arg[0]")])
    );
    assert_eq!(
        errors("(data (Box a) (B a))\n(data (V e) (V (Box [io])))"),
        pairs(&[("type.kind_mismatch", "V/ctor[0]/field[0]/arg[0]")])
    );
}

#[test]
fn exact_printing_of_row_arguments_round_trips_through_annotations() {
    let src = format!(
        "{ASK}{H}(def mk (fn () (H (fn (x) (+ x (ask))))))\n\
         (def call (fn (h n) (match h ((H f) (f n)))))\n\
         (def p : (Handler []) (H (fn (x) x)))"
    );
    let checked = run(&src).unwrap();
    for d in &checked.defs {
        let text = type_text(&d.scheme.to_surface_exact());
        let back = annotation_scheme(
            &checked.env,
            &parse_type(&text).unwrap(),
            &AstPath::root("t"),
        )
        .unwrap();
        assert_eq!(back.ty, d.scheme.ty, "{text}");
        assert_eq!(
            (back.rows, back.vars.len()),
            (d.scheme.rows, d.scheme.vars.len()),
            "{text}"
        );
    }
}

#[test]
fn row_arguments_never_elide_their_tail() {
    assert_eq!(
        types(&format!(
            "{ASK}{H}(def wrap : (forall (e) (-> (Handler [Ask | e]) Int)) (fn (h) 1))"
        )),
        pairs(&[("wrap", "(forall (e) (-> (Handler [Ask | e]) Int))")])
    );
}

#[test]
fn label_arguments_in_row_arguments_count_for_negativity() {
    let op = "(effect (Op a) (op : (-> a Int)))\n";
    let use_it = "(def f (fn (r) (match r ((R h) 1))))";
    for data in [
        format!("{H}(data Rec (R (Handler [(Op Rec)])))\n"),
        "(data Rec (R (-> Int (! [(Op Rec)] Int))))\n".to_string(),
    ] {
        let checked = run(&format!("{op}{data}{use_it}")).unwrap();
        assert!(checked.env.data("Rec").unwrap().negative, "{data}");
        // Matching a negative type has div.
        assert_eq!(
            errors(&format!(
                "{op}{data}(def f : (-> Rec (! [] Int)) (fn (r) (match r ((R h) 1))))"
            ))[0]
                .0,
            "type.effect_mismatch",
            "{data}"
        );
    }
}

#[test]
fn an_effect_parameter_at_a_row_position_is_a_kind_mismatch() {
    assert_eq!(
        errors(&format!("{H}(effect (E a) (op : (-> (Handler a) Int)))")),
        pairs(&[("type.kind_mismatch", "E/op[0]/sig")])
    );
}
