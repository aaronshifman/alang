#![allow(clippy::result_large_err)]

use alang_syntax::{parse_program, print_program};
use alang_types::*;

#[test]
fn env_has_the_prelude_types_and_constructors() {
    let env = Env::new();
    let names: Vec<&str> = PRELUDE.iter().map(|(n, _)| *n).collect();
    assert_eq!(
        names,
        ["Option", "Either", "Pair", "Result", "IoError", "FileInfo"]
    );
    let opt = env.data("Option").unwrap();
    assert_eq!(opt.params, ["a"]);
    let ctors: Vec<&str> = opt.ctors.iter().map(|c| c.name.as_str()).collect();
    assert_eq!(ctors, ["None", "Some"]);
    assert_eq!(env.ctor("Err").unwrap().type_name, "Result");
    assert_eq!(
        env.ctor("Other").unwrap().fields,
        vec![Ty::Con("String".into(), vec![])]
    );
    assert!(env.data("IoError").unwrap().first_order);
}

#[test]
fn prelude_sources_are_canonical() {
    for (name, src) in PRELUDE.iter().chain(PRELUDE_NET).chain(PRELUDE_TLS) {
        let forms = parse_program(src).unwrap();
        assert_eq!(print_program(&forms).trim_end(), *src, "{name}");
    }
}

#[test]
fn prelude_names_cannot_be_redefined() {
    let check = |src: &str| {
        let forms = parse_program(src).unwrap();
        check_program(&Env::new(), &forms).unwrap_err()[0]
            .code
            .clone()
    };
    assert_eq!(
        check("(data (Option a) (Nada) (Algo a))"),
        "resolve.duplicate_type"
    );
    assert_eq!(check("(data Maybe (Some))"), "resolve.duplicate_ctor");
}

#[test]
fn prelude_values_type_check() {
    let forms = parse_program(
        "(def f (fn (r) (match r ((Ok x) (Some x)) ((Err (NotFound)) (None)) ((Err _) (None)))))",
    )
    .unwrap();
    let c = check_program(&Env::new(), &forms).unwrap();
    let t = type_text(&c.defs[0].scheme.to_surface());
    assert_eq!(t, "(forall (a) (-> (Result a IoError) (Option a)))");
}
