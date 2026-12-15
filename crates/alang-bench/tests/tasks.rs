//! Every bench task under bench/tasks: its checkers fail on setup alone and pass once its
//! hidden reference solution is applied.

mod common;

use alang_bench::image::{Base, apply, base_image, fresh_image, run_checks};
use alang_bench::task::{Task, load_all};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

fn tasks_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../bench/tasks")
}

fn copy_dir(from: &Path, to: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(to)?;
    for e in std::fs::read_dir(from)? {
        let e = e?;
        let dest = to.join(e.file_name());
        if e.file_type()?.is_dir() {
            copy_dir(&e.path(), &dest)?;
        } else {
            std::fs::copy(e.path(), dest)?;
        }
    }
    Ok(())
}

/// A run dir with a fresh image, the task's files/ and its setup applied.
fn prepared(base: &Base, t: &Task) -> Result<(tempfile::TempDir, PathBuf), String> {
    let run = tempfile::tempdir().map_err(|e| e.to_string())?;
    let img = fresh_image(base, run.path())?;
    if let Some(files) = &t.files {
        copy_dir(files, run.path()).map_err(|e| format!("copy files/: {e}"))?;
    }
    apply(common::alang(), &img, run.path(), &t.dir, &t.setup)?;
    Ok((run, img))
}

/// Ok, or why the task is presolved, unsolvable or broken.
fn verify(base: &Base, t: &Task) -> Result<(), String> {
    if t.prompt.trim().is_empty() {
        return Err("empty prompt.md".into());
    }
    if t.checks.len() < 3 {
        return Err(format!("only {} checks; need at least 3", t.checks.len()));
    }
    if t.solution.is_empty() {
        return Err("no solution/".into());
    }
    let (run, img) = prepared(base, t)?;
    let before = run_checks(common::alang(), &img, run.path(), &t.checks);
    if before.passed == before.total {
        return Err("every check passes on setup alone".into());
    }
    apply(common::alang(), &img, run.path(), &t.dir, &t.solution)?;
    let after = run_checks(common::alang(), &img, run.path(), &t.checks);
    if after.passed != after.total {
        return Err(format!(
            "solution passes {}/{}:\n    {}",
            after.passed,
            after.total,
            after.failures.join("\n    ")
        ));
    }
    Ok(())
}

#[test]
fn every_task_is_solvable_and_not_presolved() {
    let tasks = load_all(&tasks_dir(), &[]).unwrap();
    assert!(
        !tasks.is_empty(),
        "no tasks under {}",
        tasks_dir().display()
    );
    common::alang();
    let base = base_image().unwrap();
    let queue = Mutex::new(tasks.iter());
    let failures = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                loop {
                    let Some(t) = queue.lock().unwrap().next() else {
                        break;
                    };
                    if let Err(e) = verify(&base, t) {
                        failures.lock().unwrap().push(format!("{}: {e}", t.id));
                    }
                }
            });
        }
    });
    let failures = failures.into_inner().unwrap();
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

#[test]
#[ignore = "enabled once tasks 7-12 land (BM1 T8)"]
fn there_are_about_twelve_tasks() {
    let n = load_all(&tasks_dir(), &[]).unwrap().len();
    assert!((10..=14).contains(&n), "{n} tasks");
}
