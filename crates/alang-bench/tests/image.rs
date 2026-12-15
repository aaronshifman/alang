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
fn bad_args_step_names_its_file() {
    let run = tempfile::tempdir().unwrap();
    let img = fresh_image(base(), run.path()).unwrap();
    let e = apply(
        common::alang(),
        &img,
        run.path(),
        run.path(),
        &[Step::Args {
            cmd: "nosuchcmd".into(),
            args: vec!["x".into()],
            path: run.path().join("02-nosuchcmd.args"),
        }],
    )
    .unwrap_err();
    assert!(e.contains("02-nosuchcmd.args"), "{e}");
    assert!(e.chars().count() < 400, "{e}");
}

#[test]
fn clear_log_removes_a_log() {
    let run = tempfile::tempdir().unwrap();
    let img = fresh_image(base(), run.path()).unwrap();
    let log = alang_mcp::log::path(&img);
    std::fs::write(&log, "{}\n").unwrap();
    clear_log(&img);
    assert!(!log.exists());
}

#[test]
fn fresh_image_skips_the_log_sidecar() {
    let src = tempfile::tempdir().unwrap();
    let img = fresh_image(base(), src.path()).unwrap();
    // A log beside the base must not travel: fake one by copying from a run dir as the base.
    std::fs::write(alang_mcp::log::path(&img), "{}\n").unwrap();
    let names = alang_bench::image::sidecars(&img).unwrap();
    assert!(
        names.iter().all(|n| !n.ends_with(".interactions.jsonl")),
        "{names:?}"
    );
    assert!(names.iter().any(|n| n == "code.db"), "{names:?}");
}

#[test]
fn args_steps_substitute_task_and_run_dirs() {
    let run = tempfile::tempdir().unwrap();
    let task = tempfile::tempdir().unwrap();
    let img = fresh_image(base(), run.path()).unwrap();
    // {task}: the task dir passed to apply (not derived from the step file); {dir}: the run dir.
    std::fs::create_dir_all(task.path().join("setup")).unwrap();
    std::fs::write(task.path().join("setup/one.src"), "(def one 1)\n").unwrap();
    std::fs::write(run.path().join("two.al"), "(def two 2)\n").unwrap();
    let step = |cmd: &str, arg: &str, file: &str| Step::Args {
        cmd: cmd.into(),
        args: vec![arg.into()],
        path: run.path().join(file),
    };
    apply(
        common::alang(),
        &img,
        run.path(),
        task.path(),
        &[
            step("define", "{task}/setup/one.src", "01-define.args"),
            step("define", "{dir}/two.al", "02-define.args"),
        ],
    )
    .unwrap();
    let checks = vec!["(eq (+ one two) 3)".to_string()];
    let out = run_checks(common::alang(), &img, run.path(), &checks);
    assert_eq!(out.passed, 1, "{out:?}");
}
