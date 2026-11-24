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
