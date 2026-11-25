#![allow(clippy::result_large_err)]

use alang_syntax::parse_program;
use alang_types::*;

const STATE: &str = "(effect (State s) (get : (-> s)) (put : (-> s Unit)))\n";
const ASK: &str = "(effect Ask (ask : (-> Int)))\n";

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
fn operations_are_values_with_their_effect_in_the_row() {
    assert_eq!(
        types(&format!(
            "{STATE}(def g get)\n(def p put)\n(def incr (fn () (put (+ (get) 1))))"
        )),
        pairs(&[
            ("g", "(forall (a) (-> Unit (! [(State a)] a)))"),
            ("p", "(forall (a) (-> a (! [(State a)] Unit)))"),
            ("incr", "(-> Unit (! [(State Int)] Unit))"),
        ])
    );
}

#[test]
fn multi_argument_operations_put_the_label_on_the_innermost_arrow() {
    assert_eq!(
        types("(effect Kv (set : (-> String Int Unit)))\n(def s set)\n(def s1 (fn (k) (set k)))"),
        pairs(&[
            ("s", "(-> String Int (! [Kv] Unit))"),
            ("s1", "(-> String Int (! [Kv] Unit))"),
        ])
    );
}

#[test]
fn rows_in_annotations_name_user_effects() {
    assert_eq!(
        types(&format!(
            "{ASK}(def f : (-> Unit (! [Ask] Int)) (fn () (ask)))"
        )),
        pairs(&[("f", "(-> Unit (! [Ask] Int))")])
    );
    assert_eq!(
        errors(&format!(
            "{ASK}(def f : (-> Unit (! [] Int)) (fn () (ask)))"
        )),
        pairs(&[("type.effect_mismatch", "f/body/fn-body")])
    );
    assert_eq!(
        errors("(def f : (-> Unit (! [Nope] Int)) (fn () 1))"),
        pairs(&[("type.unknown_effect", "f/type/result/row")])
    );
    assert_eq!(
        errors(&format!(
            "{STATE}(def f : (-> Unit (! [State] Int)) (fn () 1))"
        )),
        pairs(&[("type.kind_mismatch", "f/type/result/row")])
    );
}

#[test]
fn malformed_effects_are_refused() {
    assert_eq!(
        errors("(effect Empty)"),
        pairs(&[("type.handler_ops", "Empty")])
    );
    assert_eq!(
        errors("(effect E (op : (-> (-> Int (! [io] Int)) Int)))"),
        pairs(&[("type.misplaced_effect", "E/op[0]/sig/arg[0]/result")])
    );
    assert_eq!(
        errors("(effect E (op : (-> a Int)))"),
        pairs(&[("type.unbound_type_var", "E/op[0]/sig/arg[0]")])
    );
    assert_eq!(
        errors("(effect E (op : (-> Int)) (op : (-> Int)))"),
        pairs(&[("resolve.duplicate_def", "E/op[1]")])
    );
    assert_eq!(
        errors("(effect E (op : (-> Int)))\n(def op 1)"),
        pairs(&[("resolve.duplicate_def", "op")])
    );
    assert_eq!(
        errors("(effect E (op : (-> Int)))\n(data E (MkE))"),
        pairs(&[("resolve.duplicate_type", "E")])
    );
}

#[test]
fn effects_may_not_recur_through_data_or_other_effects() {
    assert_eq!(
        errors("(effect R (op : (-> D Int)))\n(data D (MkD (-> Int (! [R] Int))))"),
        pairs(&[("type.recursive_effect", "R")])
    );
    assert_eq!(
        types("(data Box (MkBox Int))\n(effect R (op : (-> Box Int)))\n(def f op)").len(),
        1
    );
}

#[test]
fn nested_arrows_in_operations_have_every_builtin_effect() {
    assert_eq!(
        types("(effect E (op : (-> (-> Int Int) Int)))\n(def f op)"),
        pairs(&[(
            "f",
            "(-> (-> Int (! [io st exn div async] Int)) (! [E] Int))"
        )])
    );
}

#[test]
fn data_and_effects_are_checked_in_dependency_order_whatever_the_source_order() {
    assert_eq!(
        types(
            "(data H (MkH (-> Int (! [Log] Int))))\n\
             (effect Log (log : (-> Msg Unit)))\n\
             (data Msg (MkMsg String))\n\
             (def say (fn (s) (log (MkMsg s))))"
        ),
        pairs(&[("say", "(-> String (! [Log] Unit))")])
    );
}

#[test]
fn an_operation_clashes_with_built_ins_and_other_effects_operations() {
    assert_eq!(
        errors("(effect E (print : (-> Int)))"),
        pairs(&[("resolve.builtin_name", "E/op[0]")])
    );
    assert_eq!(
        errors("(effect E (op : (-> Int)))\n(effect F (op : (-> Int)))"),
        pairs(&[("resolve.duplicate_def", "F/op[0]")])
    );
}
