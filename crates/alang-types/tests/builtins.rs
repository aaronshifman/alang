use std::collections::HashSet;

use alang_syntax::is_var_name;
use alang_types::*;

fn builtin_type(name: &str) -> String {
    type_text(&Env::new().builtins[name].to_surface())
}

#[test]
fn every_builtin_has_a_valid_unique_name_and_parses() {
    let env = Env::new();
    let mut seen = HashSet::new();
    for (name, _) in BUILTINS {
        assert!(is_var_name(name), "`{name}` is not a valid variable name");
        assert!(seen.insert(*name), "`{name}` is listed twice");
        assert!(env.builtins.contains_key(*name));
    }
    assert_eq!(env.builtins.len(), BUILTINS.len());
}

#[test]
fn builtin_types_print_canonically() {
    assert_eq!(builtin_type("+"), "(-> Int Int Int)");
    assert_eq!(builtin_type("args"), "(-> Unit (! [io] (Array String)))");
    assert_eq!(
        builtin_type("array-get"),
        "(forall (a) (-> (Array a) Int (! [st exn] a)))"
    );
    assert_eq!(
        builtin_type("panic"),
        "(forall (a) (-> String (! [exn] a)))"
    );
}

#[test]
fn only_structural_builtins_are_first_order() {
    let env = Env::new();
    for name in STRUCTURAL {
        let s = &env.builtins[*name];
        assert!(
            !s.vars.is_empty() && s.vars.iter().all(|v| v.first_order),
            "{name}"
        );
    }
    assert!(
        env.builtins["array-get"]
            .vars
            .iter()
            .all(|v| !v.first_order)
    );
    assert_eq!(builtin_type("show"), "(forall (a) (-> a String))");
}

#[test]
fn println_and_float_comparisons_exist() {
    assert_eq!(builtin_type("println"), "(-> String (! [io exn] Unit))");
    for op in ["<.", "<=.", ">.", ">=."] {
        assert_eq!(builtin_type(op), "(-> Float Float Bool)", "{op}");
    }
}

#[test]
fn concurrency_builtins_flag_their_boundary_variables() {
    let env = alang_types::Env::new();
    let flags = |name: &str| -> Vec<(String, bool)> {
        env.builtins[name]
            .vars
            .iter()
            .map(|v| (v.name.clone(), v.sendable))
            .collect()
    };
    assert_eq!(
        flags("with-mutex"),
        [("a".into(), true), ("b".into(), false)]
    );
    assert_eq!(flags("race"), [("a".into(), true), ("b".into(), true)]);
    assert_eq!(flags("await"), [("a".into(), false)]);
    assert_eq!(
        builtin_type("spawn"),
        "(forall (a e) (-> Scope (-> Unit (! e a)) (! [exn async | e] (Task a))))"
    );
}
