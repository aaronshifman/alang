#![allow(clippy::result_large_err)]

use alang_store::Codebase;

fn refused(defs: &[&str]) -> String {
    let mut c = Codebase::open_in_memory().unwrap();
    for d in defs {
        c.define(d).unwrap();
    }
    let out = std::env::temp_dir().join(format!("alang-unsupported-v-{}", std::process::id()));
    let ds = alang_llvm::build(&c, "main", &out).unwrap_err();
    assert_eq!(ds[0].code, "build.unsupported", "{}", ds[0].message);
    ds[0].message.clone()
}

#[test]
fn cancellation_does_not_build_natively_yet() {
    for (prim, body) in [
        ("cancel", "(scope (fn (s) (cancel (spawn s (fn () unit)))))"),
        ("timeout", "(let ((x (timeout 5 (fn () 1)))) unit)"),
        ("race", "(let ((x (race (fn () 1) (fn () 2)))) unit)"),
    ] {
        let m = refused(&[&format!("(def main (fn () {body}))")]);
        assert!(m.contains(&format!("`{prim}`")), "{m}");
        assert!(m.contains("C4") || m.contains("cancellation"), "{m}");
    }
}

#[test]
fn a_caf_initializer_using_cancellation_is_refused() {
    let m = refused(&[
        "(def c (timeout 1 (fn () 1)))",
        "(def main (fn () (let ((x c)) unit)))",
    ]);
    assert!(m.contains("`timeout`"), "{m}");
}

#[test]
fn a_cancellation_primitive_used_as_a_value_is_refused() {
    refused(&["(def main (fn () (let ((f race)) unit)))"]);
}
