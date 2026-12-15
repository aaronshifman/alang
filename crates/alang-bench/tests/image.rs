mod common;

use alang_bench::image::{Base, apply, base_image, clear_log, fresh_image, run_checks};
use alang_bench::task::Step;
use std::sync::OnceLock;

fn base() -> &'static Base {
    static B: OnceLock<Base> = OnceLock::new();
    B.get_or_init(|| base_image().unwrap())
}

#[test]
fn checks_pass_and_fail_individually() {
    let run = tempfile::tempdir().unwrap();
    let img = fresh_image(base(), run.path()).unwrap();
    let src = run.path().join("setup.al");
    std::fs::write(&src, "(def double (fn (x) (* 2 x)))\n").unwrap();
    apply(
        common::alang(),
        &img,
        run.path(),
        &[Step::File {
            cmd: "define".into(),
            path: src,
        }],
    )
    .unwrap();
    let checks: Vec<String> = ["(eq (double 2) 4)", "(eq (double 3) 7)", "(nope)"]
        .map(String::from)
        .to_vec();
    let out = run_checks(common::alang(), &img, run.path(), &checks);
    assert_eq!((out.passed, out.total), (1, 3), "{out:?}");
    assert_eq!(out.failures.len(), 2);
    assert!(
        out.failures[0].starts_with("(eq (double 3) 7) =>"),
        "{:?}",
        out.failures
    );
}

#[test]
fn bad_step_names_its_file() {
    let run = tempfile::tempdir().unwrap();
    let img = fresh_image(base(), run.path()).unwrap();
    let src = run.path().join("01-bad.al");
    std::fs::write(&src, "(def").unwrap();
    let e = apply(
        common::alang(),
        &img,
        run.path(),
        &[Step::File {
            cmd: "define".into(),
            path: src,
        }],
    )
    .unwrap_err();
    assert!(e.contains("01-bad.al"), "{e}");
}

#[test]
fn clear_log_removes_the_setup_log() {
    let run = tempfile::tempdir().unwrap();
    let img = fresh_image(base(), run.path()).unwrap();
    let src = run.path().join("setup.al");
    std::fs::write(&src, "(def one 1)\n").unwrap();
    apply(
        common::alang(),
        &img,
        run.path(),
        &[Step::File {
            cmd: "define".into(),
            path: src,
        }],
    )
    .unwrap();
    clear_log(&img);
    assert!(!alang_mcp::log::path(&img).exists());
}
