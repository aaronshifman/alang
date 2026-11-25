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

fn diags(src: &str) -> Vec<alang_syntax::Diagnostic> {
    check_program(&Env::new(), &parse_program(src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: expected errors"))
}

fn errors_in(env: &Env, src: &str) -> Vec<(String, String)> {
    let mut v: Vec<(String, String)> = check_program(env, &parse_program(src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: expected errors"))
        .into_iter()
        .map(|d| (d.code, d.path.unwrap_or_default()))
        .collect();
    v.sort();
    v
}

fn stored(src: &str) -> Env {
    run(src).unwrap_or_else(|e| panic!("{src}: {e:?}")).env
}

fn hint_of(src: &str, code: &str) -> String {
    diags(src)
        .into_iter()
        .find(|d| d.code == code)
        .unwrap_or_else(|| panic!("{src}: no {code}"))
        .hint
        .unwrap_or_default()
}

#[test]
fn an_effect_may_not_take_a_known_type_or_effect_name() {
    assert_eq!(
        errors("(effect Int (op : (-> Int)))"),
        pairs(&[("resolve.duplicate_type", "Int")])
    );
    let env = stored("(data Box (MkBox Int))\n(effect Log (log : (-> String Unit)))");
    assert_eq!(
        errors_in(&env, "(effect Box (op : (-> Int)))"),
        pairs(&[("resolve.duplicate_type", "Box")])
    );
    assert_eq!(
        errors_in(&env, "(effect Log (op : (-> Int)))"),
        pairs(&[("resolve.duplicate_type", "Log")])
    );
    assert_eq!(
        errors_in(&env, "(data Log (MkLog))"),
        pairs(&[("resolve.duplicate_type", "Log")])
    );
}

#[test]
fn an_operation_clashes_with_stored_definitions_and_operations() {
    let env = stored("(effect Log (log : (-> String Unit)))\n(def taken 1)");
    assert_eq!(
        errors_in(&env, "(effect E (taken : (-> Int)))"),
        pairs(&[("resolve.duplicate_def", "E/op[0]")])
    );
    assert_eq!(
        errors_in(&env, "(effect E (log : (-> Int)))"),
        pairs(&[("resolve.duplicate_def", "E/op[0]")])
    );
    assert_eq!(
        errors_in(&env, "(def log 1)"),
        pairs(&[("resolve.duplicate_def", "log")])
    );
}

#[test]
fn a_recursive_effect_is_the_only_error_it_causes() {
    assert_eq!(
        errors(
            "(effect A (a : (-> B Int)))\n\
             (data B (MkB (-> Int (! [A] Int))))\n\
             (data C (MkC (-> Int (! [A] Int))))\n\
             (def f a)"
        ),
        pairs(&[("type.recursive_effect", "A")])
    );
}

#[test]
fn effects_may_not_recur_through_each_other() {
    assert_eq!(
        errors(
            "(effect A (a : (-> DA Int)))\n\
             (data DA (MkDA (-> Int (! [B] Int))))\n\
             (effect B (b : (-> DB Int)))\n\
             (data DB (MkDB (-> Int (! [A] Int))))"
        ),
        pairs(&[
            ("type.recursive_effect", "A"),
            ("type.recursive_effect", "B")
        ])
    );
}

#[test]
fn effects_may_not_recur_through_a_label_in_a_data_argument() {
    assert_eq!(
        errors(
            "(data (L a) (N) (K a (L a)))\n\
             (effect R (op : (-> D Int)))\n\
             (data D (MkD (L (-> Int (! [R] Int)))))"
        ),
        pairs(&[("type.recursive_effect", "R")])
    );
}

#[test]
fn a_written_row_in_an_operation_is_misplaced_not_recursive() {
    assert_eq!(
        errors("(effect E (op : (-> (-> Int (! [E] Int)) Int)))"),
        pairs(&[("type.misplaced_effect", "E/op[0]/sig/arg[0]/result")])
    );
}

#[test]
fn a_local_shadows_an_operation() {
    assert_eq!(
        types(&format!("{STATE}(def f (fn (get) (+ get 1)))")),
        pairs(&[("f", "(-> Int Int)")])
    );
}

#[test]
fn operation_schemes_quantify_the_effect_parameters() {
    let env = stored("(effect (E a) (op : (-> a Int a)))\n(effect (U a) (u : (-> Int)))");
    let scheme = |n: &str| {
        let (e, i) = env.op(n).unwrap();
        type_text(&e.ops[i].scheme.to_surface())
    };
    assert_eq!(scheme("op"), "(forall (a) (-> a Int (! [(E a)] a)))");
    assert_eq!(scheme("u"), "(forall (a) (-> Unit (! [(U a)] Int)))");
}

#[test]
fn an_operation_reference_is_core_op() {
    let checked = run(&format!("{STATE}(def g get)")).unwrap();
    assert!(
        matches!(
            &checked.defs[0].body,
            Core::Op { effect, index: 0, .. } if effect == "State"
        ),
        "{:?}",
        checked.defs[0].body
    );
}

#[test]
fn hints_for_misused_names_and_rows() {
    assert!(
        hint_of(
            &format!("{STATE}(def f (fn () (gte)))"),
            "resolve.unknown_var"
        )
        .contains("get")
    );
    assert!(
        hint_of(
            &format!("{ASK}(def f : (-> Ask Int) (fn (x) 1))"),
            "resolve.unknown_type"
        )
        .contains("(! [Ask] T)")
    );
    assert!(
        hint_of(
            "(def f : (-> Unit (! [Int] Int)) (fn () 1))",
            "type.unknown_effect"
        )
        .contains("is a type, not an effect")
    );
    assert!(
        hint_of(
            &format!(
                "{ASK}(effect E (op : (-> (-> Int Int) Int)))\n(def f (fn () (op (fn (x) (ask)))))"
            ),
            "type.effect_mismatch"
        )
        .contains("only built-in effects")
    );
}

#[test]
fn type_declaration_errors_follow_source_order() {
    let src = "(effect E (op : (-> D Int)) (op2 : (-> Zz Int)))\n(data D (MkD Qq))";
    let paths: Vec<String> = diags(src)
        .into_iter()
        .map(|d| d.path.unwrap_or_default())
        .collect();
    assert_eq!(paths, vec!["E/op[1]/sig/arg[0]", "D/ctor[0]/field[0]"]);
}
