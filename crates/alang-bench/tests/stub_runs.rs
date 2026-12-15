//! End-to-end `alang-bench run` with the stub agent in place of `claude`.

mod common;

use alang_bench::proc::{Ended, run_capped};
use alang_bench::report::{Report, RunResult};
use serde_json::{Value, json};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::Duration;
use tempfile::TempDir;

const DOUBLE: &str = "(def double (fn (x) (* 2 x)))";

struct Out {
    status: Option<i32>,
    stdout: String,
    stderr: String,
}

/// Runs `alang-bench run` with the stub, task dir `root/tasks`, stub dir `root/stub`, and
/// output `root/out`, bounded at 120 s.
fn bench(root: &Path, claude: &str, extra: &[&str]) -> Out {
    bench_from(root, None, claude, common::alang(), extra)
}

/// As `bench`, run from `cwd` (relative tool paths resolve against it) with `alang`.
fn bench_from(root: &Path, cwd: Option<&Path>, claude: &str, alang: &Path, extra: &[&str]) -> Out {
    let (so, se) = (root.join("bench.out"), root.join("bench.err"));
    let mut cmd = Command::new(common::bench());
    cmd.arg("run")
        .args(["--claude", claude, "--alang"])
        .arg(alang)
        .arg("--tasks-dir")
        .arg(root.join("tasks"))
        .arg("--out")
        .arg(root.join("out"))
        .args(["--runs", "1", "--model", "stub"])
        .args(extra)
        .env("BM1_STUB_DIR", root.join("stub"))
        .stdin(Stdio::null())
        .stdout(std::fs::File::create(&so).unwrap())
        .stderr(std::fs::File::create(&se).unwrap());
    if let Some(d) = cwd {
        cmd.current_dir(d);
    }
    let (ended, _) = run_capped(&mut cmd, Duration::from_secs(120), &mut || None).unwrap();
    let status = match ended {
        Ended::Exited(s) => s.code(),
        _ => panic!("alang-bench did not finish within 120 s"),
    };
    Out {
        status,
        stdout: std::fs::read_to_string(so).unwrap(),
        stderr: std::fs::read_to_string(se).unwrap(),
    }
}

/// A root with task `ok` (checking `check`) and a stub script for it.
fn setup(check: &str, script: Value) -> TempDir {
    let root = tempfile::tempdir().unwrap();
    common::write_task(
        &root.path().join("tasks"),
        "ok",
        "Define double.",
        check,
        None,
    );
    std::fs::create_dir_all(root.path().join("stub")).unwrap();
    std::fs::write(root.path().join("stub/ok.json"), script.to_string()).unwrap();
    root
}

fn results(root: &Path, extra: &[&str]) -> Vec<RunResult> {
    let out = bench(root, common::stub(), extra);
    assert_eq!(out.status, Some(0), "stderr: {}", out.stderr);
    report(root)
        .tasks
        .into_iter()
        .flat_map(|t| t.runs)
        .collect()
}

/// The single JSON report under `root/out`; also checks the partial file is gone.
fn report(root: &Path) -> Report {
    let files: Vec<_> = std::fs::read_dir(root.join("out"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert!(
        files
            .iter()
            .all(|f| !f.to_string_lossy().contains("partial")),
        "{files:?}"
    );
    let json: Vec<_> = files
        .iter()
        .filter(|f| f.extension().is_some_and(|e| e == "json"))
        .collect();
    assert_eq!(json.len(), 1, "{files:?}");
    serde_json::from_str(&std::fs::read_to_string(json[0]).unwrap()).unwrap()
}

fn one(root: &Path, extra: &[&str]) -> RunResult {
    let mut rs = results(root, extra);
    assert_eq!(rs.len(), 1, "{rs:?}");
    rs.pop().unwrap()
}

fn define_double_then_eval() -> Value {
    json!([
        {"tool": "define", "args": {"source": DOUBLE}},
        {"tool": "eval", "args": {"expr": "(double 2)"}},
    ])
}

#[test]
fn completed_when_checks_pass() {
    let root = setup(
        "(eq (double 2) 4)",
        json!({"steps": define_double_then_eval()}),
    );
    let r = one(root.path(), &[]);
    assert!(r.completed, "{r:?}");
    assert_eq!(r.cause, None);
    assert_eq!((r.task.as_str(), r.run), ("ok", 1));
    assert_eq!((r.checks_passed, r.checks_total), (1, 1));
    assert_eq!(r.metrics.tool_calls, 2, "{r:?}");
    assert_eq!(r.metrics.error_calls, 0, "{r:?}");
    assert_eq!(r.metrics.clients, vec!["bm1-stub 1"]);
}

#[test]
fn failing_checker_is_not_completed() {
    let root = setup(
        "(eq (double 2) 5)",
        json!({"steps": define_double_then_eval()}),
    );
    let r = one(root.path(), &[]);
    assert!(!r.completed);
    assert_eq!(r.cause.as_deref(), Some("checks_failed"));
    assert!(!r.check_failures.is_empty(), "{r:?}");
}

#[test]
fn retry_loop_is_counted() {
    let bad = json!({"tool": "eval", "args": {"expr": "(dobule 2)"}});
    let mut steps = vec![bad.clone(), bad];
    steps.extend(
        define_double_then_eval()
            .as_array()
            .unwrap()
            .iter()
            .cloned(),
    );
    let root = setup("(eq (double 2) 4)", json!({"steps": steps}));
    let r = one(root.path(), &[]);
    assert!(r.completed, "{r:?}");
    assert_eq!(r.metrics.retry_loops, 1, "{r:?}");
    assert_eq!(r.metrics.error_calls, 2, "{r:?}");
    assert!(
        r.metrics
            .error_codes
            .keys()
            .any(|k| k.starts_with("resolve.")),
        "{:?}",
        r.metrics.error_codes
    );
}

#[test]
fn turn_cap_stops_the_agent() {
    let mut steps = vec![];
    for _ in 0..5 {
        steps.push(json!({"tool": "ls", "args": {}}));
        steps.push(json!({"sleep_ms": 200}));
    }
    let root = setup("(eq 1 1)", json!({"steps": steps}));
    let r = one(root.path(), &["--turns", "2"]);
    assert!(!r.completed);
    assert_eq!(r.cause.as_deref(), Some("turn_cap"), "{r:?}");
}

#[test]
fn time_cap_stops_the_agent() {
    let root = setup("(eq 1 1)", json!({"steps": [{"sleep_ms": 30000}]}));
    let r = one(root.path(), &["--timeout", "1"]);
    assert!(!r.completed);
    assert_eq!(r.cause.as_deref(), Some("time_cap"), "{r:?}");
    assert!(r.wall_ms < 20_000, "{r:?}");
}

#[test]
fn nonzero_claude_exit_is_reported() {
    let root = setup(
        "(eq (double 2) 4)",
        json!({"steps": define_double_then_eval(), "exit_code": 3}),
    );
    let r = one(root.path(), &[]);
    assert!(!r.completed);
    assert_eq!(r.checks_passed, 1);
    assert_eq!(r.cause.as_deref(), Some("claude_exit:3"), "{r:?}");
}

#[test]
fn keep_copies_the_run_dir() {
    let root = setup(
        "(eq (double 2) 4)",
        json!({"steps": define_double_then_eval()}),
    );
    let keep = root.path().join("keep");
    let r = one(root.path(), &["--keep", keep.to_str().unwrap()]);
    assert!(r.completed, "{r:?}");
    let run = keep.join("ok-1");
    for f in ["code.db", "mcp.json", "claude.json", "claude.stderr"] {
        assert!(run.join(f).exists(), "{f} missing from the kept run dir");
    }
    let log = std::fs::read_to_string(run.join("code.db.interactions.jsonl")).unwrap();
    let lines: Vec<Value> = log
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines.len(), 2, "{log}");
    for l in &lines {
        assert_eq!(l["client"]["name"], "bm1-stub", "{l}");
        assert!(l["session"].is_string(), "{l}");
    }
    let claude: Value =
        serde_json::from_str(&std::fs::read_to_string(run.join("claude.json")).unwrap()).unwrap();
    assert_eq!(claude["result"], "stub done");
}

#[test]
fn dry_run_prints_the_claude_command_and_runs_nothing() {
    let root = tempfile::tempdir().unwrap();
    common::write_task(
        &root.path().join("tasks"),
        "ok",
        "Define double.",
        "(eq 1 1)",
        None,
    );
    // No stub dir exists; the claude binary does not either.
    let out = bench(root.path(), "/nonexistent", &["--dry-run"]);
    assert_eq!(out.status, Some(0), "stderr: {}", out.stderr);
    assert!(
        out.stdout.starts_with("ok: /nonexistent -p "),
        "{}",
        out.stdout
    );
    assert!(out.stdout.contains("--strict-mcp-config"), "{}", out.stdout);
    assert!(out.stdout.contains("mcp__alang"), "{}", out.stdout);
    assert!(out.stdout.contains("Define double."), "{}", out.stdout);
    assert!(!root.path().join("out").exists());
}

#[test]
fn turn_cap_counts_calls_made_before_the_agent_exits() {
    // No sleeps: all calls land between two polls, so only the after-exit recount sees them.
    let steps: Vec<Value> = (0..5).map(|_| json!({"tool": "ls", "args": {}})).collect();
    let root = setup("(eq 1 1)", json!({"steps": steps}));
    let r = one(root.path(), &["--turns", "2"]);
    assert!(!r.completed);
    assert_eq!(r.cause.as_deref(), Some("turn_cap"), "{r:?}");
}

#[test]
fn relative_tool_paths_work_from_the_run_dir() {
    let root = setup(
        "(eq (double 2) 4)",
        json!({"steps": define_double_then_eval()}),
    );
    let bin_dir = common::alang().parent().unwrap();
    let stub = Path::new(common::stub());
    assert_eq!(stub.parent().unwrap(), bin_dir);
    let claude = format!("./{}", stub.file_name().unwrap().to_str().unwrap());
    let out = bench_from(
        root.path(),
        Some(bin_dir),
        &claude,
        Path::new("./alang"),
        &[],
    );
    assert_eq!(out.status, Some(0), "stderr: {}", out.stderr);
    let r = report(root.path()).tasks.remove(0).runs.remove(0);
    assert!(r.completed, "{r:?}");
    assert_eq!(r.metrics.tool_calls, 2, "{r:?}");
}

#[test]
fn reports_are_written_progress_goes_to_stderr_and_compare_works() {
    let root = setup(
        "(eq (double 2) 4)",
        json!({"steps": define_double_then_eval()}),
    );
    let out = bench(root.path(), common::stub(), &[]);
    assert_eq!(out.status, Some(0), "stderr: {}", out.stderr);
    assert!(
        out.stderr.contains("ok 1: completed, 2 calls,"),
        "{}",
        out.stderr
    );
    assert!(out.stdout.contains("**overall**"), "{}", out.stdout);
    let rep = report(root.path());
    assert_eq!(rep.model, "stub");
    assert_eq!(rep.overall.completed, 1);
    let names: Vec<String> = std::fs::read_dir(root.path().join("out"))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    assert!(names.iter().any(|n| n.ends_with("-stub.json")), "{names:?}");
    assert!(names.iter().any(|n| n.ends_with("-stub.md")), "{names:?}");
    let json = root
        .path()
        .join("out")
        .join(names.iter().find(|n| n.ends_with(".json")).unwrap());
    let cmp = Command::new(common::bench())
        .arg("compare")
        .arg(&json)
        .arg(&json)
        .output()
        .unwrap();
    assert!(cmp.status.success());
    let text = String::from_utf8(cmp.stdout).unwrap();
    assert!(
        text.contains("overall.completed_rate: 1.00 -> 1.00 (+0.00)"),
        "{text}"
    );
    let bad = Command::new(common::bench())
        .args(["compare", "/nonexistent.json"])
        .arg(&json)
        .output()
        .unwrap();
    assert_eq!(bad.status.code(), Some(2));
}

#[test]
fn existing_partial_file_is_left_alone() {
    let root = setup(
        "(eq (double 2) 4)",
        json!({"steps": define_double_then_eval()}),
    );
    let out = root.path().join("out");
    std::fs::create_dir_all(&out).unwrap();
    let date = alang_bench::report::today_utc();
    let old = out.join(format!("{date}-stub.partial.jsonl"));
    std::fs::write(&old, "left by a crashed run\n").unwrap();
    let o = bench(root.path(), common::stub(), &[]);
    assert_eq!(o.status, Some(0), "stderr: {}", o.stderr);
    assert_eq!(
        std::fs::read_to_string(&old).unwrap(),
        "left by a crashed run\n"
    );
    let names: Vec<String> = std::fs::read_dir(&out)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    assert_eq!(
        names.iter().filter(|n| n.contains("partial")).count(),
        1,
        "{names:?}"
    );
}

#[test]
fn setup_failure_is_reported_and_other_tasks_still_run() {
    let root = setup(
        "(eq (double 2) 4)",
        json!({"steps": define_double_then_eval()}),
    );
    // Sorts before `ok`, so the good task runs after the failure.
    common::write_task(
        &root.path().join("tasks"),
        "aaa-bad",
        "Never shown.",
        "(eq 1 1)",
        Some("(((not alang"),
    );
    let rs = results(root.path(), &[]);
    assert_eq!(rs.len(), 2, "{rs:?}");
    let bad = rs.iter().find(|r| r.task == "aaa-bad").unwrap();
    assert!(!bad.completed, "{bad:?}");
    assert!(
        bad.cause.as_deref().unwrap().starts_with("setup_failed"),
        "{bad:?}"
    );
    let ok = rs.iter().find(|r| r.task == "ok").unwrap();
    assert!(ok.completed, "{ok:?}");
}

#[test]
fn relative_tasks_dir_with_setup_steps_and_task_sources() {
    // cwd = root and `--tasks-dir tasks`: setup steps run with cwd = the run dir, so step
    // files and `{task}` must still find the task.
    let root = setup(
        "(eq (price 2) 4)\n(eq (double 2) 4)",
        json!({"steps": define_double_then_eval()}),
    );
    let task = root.path().join("tasks/ok");
    std::fs::create_dir_all(task.join("setup")).unwrap();
    std::fs::write(task.join("setup/01-define.al"), "(def price (fn (x) x))\n").unwrap();
    std::fs::write(
        task.join("setup/price.src"),
        "(def price (fn (x) (* 2 x)))\n",
    )
    .unwrap();
    std::fs::write(
        task.join("setup/02-update.args"),
        "price {task}/setup/price.src\n",
    )
    .unwrap();
    let (so, se) = (root.path().join("bench.out"), root.path().join("bench.err"));
    let mut cmd = Command::new(common::bench());
    cmd.arg("run")
        .args(["--claude", common::stub(), "--alang"])
        .arg(common::alang())
        .args(["--tasks-dir", "tasks", "--out", "out"])
        .args(["--runs", "1", "--model", "stub"])
        .env("BM1_STUB_DIR", root.path().join("stub"))
        .current_dir(root.path())
        .stdin(Stdio::null())
        .stdout(std::fs::File::create(&so).unwrap())
        .stderr(std::fs::File::create(&se).unwrap());
    let (ended, _) = run_capped(&mut cmd, Duration::from_secs(120), &mut || None).unwrap();
    let Ended::Exited(status) = ended else {
        panic!("alang-bench did not finish within 120 s");
    };
    let stderr = std::fs::read_to_string(se).unwrap();
    assert!(status.success(), "stderr: {stderr}");
    let r = report(root.path()).tasks.remove(0).runs.remove(0);
    assert!(r.completed, "{r:?}");
    assert_eq!((r.checks_passed, r.checks_total), (2, 2), "{r:?}");
}
