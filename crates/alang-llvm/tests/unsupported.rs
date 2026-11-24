#![allow(clippy::result_large_err)]

use alang_store::Codebase;

#[test]
fn concurrency_does_not_build_natively_yet() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def main (fn () (scope (fn (s) (await (spawn s (fn () unit)))))))")
        .unwrap();
    let out = std::env::temp_dir().join(format!("alang-unsupported-{}", std::process::id()));
    let ds = alang_llvm::build(&c, "main", &out).unwrap_err();
    assert_eq!(ds[0].code, "build.unsupported");
    assert!(ds[0].message.contains("`scope`"), "{}", ds[0].message);
}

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
fn a_caf_initializer_using_concurrency_is_refused() {
    let m = refused(&[
        "(def c (the (Chan Int) (chan 1)))",
        "(def main (fn () (let ((x c)) unit)))",
    ]);
    assert!(m.contains("`chan`"), "{m}");
}

#[test]
fn a_concurrency_primitive_used_as_a_value_is_refused() {
    refused(&["(def main (fn () (let ((f yield)) (f unit))))"]);
}
