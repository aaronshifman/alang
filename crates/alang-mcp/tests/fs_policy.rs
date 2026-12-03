//! The file policy of MCP runs (F1 spec §7): `eval` and debug sessions use only paths under
//! the image's directory unless the server runs with `--allow-fs`.
#![allow(clippy::result_large_err)]

use std::path::PathBuf;

use alang_mcp::{Options, Reply, Worker, tools};
use serde_json::{Value, json};

/// A fresh codebase in a temporary directory, removed when dropped.
struct Fx {
    w: Worker,
    dir: tempfile::TempDir,
}

fn fx(allow_fs: bool) -> Fx {
    let dir = tempfile::Builder::new()
        .prefix("alang-mcp-fs-")
        .tempdir()
        .unwrap();
    let w = Worker::open_with(
        dir.path().join("code.db"),
        Options {
            allow_fs,
            ..Default::default()
        },
    )
    .unwrap();
    Fx { w, dir }
}

impl Fx {
    fn call(&self, tool: &str, input: Value) -> Reply {
        let tool = tool.to_string();
        self.w
            .call_blocking(move |st| tools::dispatch(st, &tool, input))
    }

    fn ok(&self, tool: &str, input: Value) -> Value {
        self.call(tool, input)
            .unwrap_or_else(|ds| panic!("{tool}: {ds:#?}"))
    }

    fn eval(&self, expr: &str) -> Value {
        self.ok("eval", json!({ "expr": expr }))
    }
}

#[test]
fn eval_is_confined_to_the_image_directory() {
    let f = fx(false);
    std::fs::write(f.dir.path().join("data.txt"), "hi").unwrap();
    let r = f.eval("(read-file \"data.txt\")");
    assert_eq!(r["value"], "(Ok \"hi\")", "{r}");
    assert!(r.get("notes").is_none(), "{r}");
    let r = f.eval("(read-file \"/etc/hosts\")");
    assert_eq!(r["value"], "(Err (Other \"not allowed\"))", "{r}");
    assert_eq!(r["notes"][0]["code"], "fs.not_allowed", "{r}");
    let r = f.eval("(cwd)");
    assert_eq!(
        r["value"],
        format!(
            "{:?}",
            f.dir.path().canonicalize().unwrap().display().to_string()
        ),
        "{r}"
    );
}

#[test]
fn walk_dir_stops_at_an_escaping_symlink() {
    let f = fx(false);
    std::fs::create_dir_all(f.dir.path().join("t/d")).unwrap();
    std::fs::write(f.dir.path().join("t/d/x"), "").unwrap();
    std::os::unix::fs::symlink("/etc", f.dir.path().join("t/zz")).unwrap();
    let r = f.eval("(use std.fs)\n(with-real-fs (fn () (walk-dir \"t\")))");
    assert_eq!(
        r["value"], "(Err (Pair \"t/zz\" (Other \"not allowed\")))",
        "{r}"
    );
    assert_eq!(r["notes"][0]["code"], "fs.not_allowed", "{r}");
    assert!(
        r["notes"][0]["message"]
            .as_str()
            .unwrap()
            .contains("`t/zz`"),
        "{r}"
    );
}

#[test]
fn a_faulted_eval_keeps_the_fs_note() {
    let f = fx(false);
    let ds = f
        .call(
            "eval",
            json!({ "expr": "(let ((r (read-file \"/etc/hosts\"))) (panic \"x\"))" }),
        )
        .unwrap_err();
    let codes: Vec<&str> = ds.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["eval.panic", "fs.not_allowed"], "{ds:#?}");
}

#[test]
fn debug_sessions_follow_the_policy() {
    let f = fx(false);
    let r = f.ok(
        "debug_start",
        json!({ "expr": "(read-file \"/etc/hosts\")" }),
    );
    assert!(r.get("notes").is_none(), "{r}");
    let id = r["session"].clone();
    let r = f.ok("debug_step", json!({ "session": id, "mode": "continue" }));
    assert_eq!(r["value"], "(Err (Other \"not allowed\"))", "{r}");
    assert_eq!(r["ended"], true, "{r}");
    assert_eq!(r["notes"][0]["code"], "fs.not_allowed", "{r}");
}

#[test]
fn debug_sessions_with_allow_fs_are_unrestricted() {
    let f = fx(true);
    let r = f.ok(
        "debug_start",
        json!({ "expr": "(read-file \"/etc/hosts\")" }),
    );
    let id = r["session"].clone();
    let r = f.ok("debug_step", json!({ "session": id, "mode": "continue" }));
    assert!(r["value"].as_str().unwrap().starts_with("(Ok "), "{r}");
    assert!(r.get("notes").is_none(), "{r}");
}

#[test]
fn allow_fs_lifts_the_confinement() {
    let f = fx(true);
    let r = f.eval("(read-file \"/etc/hosts\")");
    assert!(r["value"].as_str().unwrap().starts_with("(Ok "), "{r}");
    assert!(r.get("notes").is_none(), "{r}");
}

/// The interaction log, relative to the image's directory.
const LOG: &str = "code.db.interactions.jsonl";

fn assert_protected(r: &Value, p: &str) {
    assert_eq!(r["value"], "(Err (Other \"not allowed\"))", "{p}: {r}");
    assert_eq!(r["notes"][0]["code"], "fs.not_allowed", "{p}: {r}");
    assert!(
        r["notes"][0]["message"]
            .as_str()
            .unwrap()
            .contains("belongs to the codebase"),
        "{p}: {r}"
    );
}

#[test]
fn eval_cannot_overwrite_the_codebase_its_log_or_an_export() {
    let f = fx(false);
    std::fs::create_dir_all(f.dir.path().join("exp")).unwrap();
    std::fs::write(f.dir.path().join("exp/.alang-export"), "alang-export 2\n").unwrap();
    for p in [
        "code.db",
        "code.db-wal",
        LOG,
        "exp/locks.txt",
        "exp/.alang-export",
        ".alang-export",
    ] {
        let r = f.eval(&format!("(write-file \"x\" {p:?})"));
        assert_protected(&r, p);
    }
    let r = f.eval("(write-file \"x\" \"code.db\")");
    let dir = f.dir.path().canonicalize().unwrap();
    assert_eq!(
        r["notes"][0]["hint"],
        format!(
            "write elsewhere under `{}`; `alang export` updates an export",
            dir.display()
        ),
        "{r}"
    );
    f.ok("ls", json!({})); // the image is intact
    let r = f.eval("(write-file \"x\" \"other.txt\")");
    assert_eq!(r["value"], "(Ok unit)", "{r}");
}

#[test]
fn allow_fs_still_protects_the_codebase() {
    let f = fx(true);
    // Relative paths are the process cwd's under `--allow-fs`; name the image absolutely.
    let db = f.dir.path().join("code.db");
    let r = f.eval(&format!(
        "(write-file \"x\" {:?})",
        db.display().to_string()
    ));
    assert_protected(&r, "code.db");
    assert_eq!(
        r["notes"][0]["hint"], "write elsewhere; `alang export` updates an export",
        "{r}"
    );
    let journal = f.dir.path().join("code.db-journal");
    let r = f.eval(&format!(
        "(write-file \"x\" {:?})",
        journal.display().to_string()
    ));
    assert_protected(&r, "code.db-journal");
    assert!(!journal.exists());
    // An export outside the image's directory is protected too.
    let exp = f.dir.path().with_extension("exp");
    let _ = std::fs::remove_dir_all(&exp);
    std::fs::create_dir_all(&exp).unwrap();
    std::fs::write(exp.join(".alang-export"), "alang-export 2\n").unwrap();
    let r = f.eval(&format!(
        "(write-file \"x\" {:?})",
        exp.join("locks.txt").display().to_string()
    ));
    let wrote = exp.join("locks.txt").exists();
    let _ = std::fs::remove_dir_all(&exp);
    assert_protected(&r, "exp/locks.txt");
    assert!(!wrote);
    f.ok("ls", json!({}));
    let r = f.eval("(read-file \"/etc/hosts\")");
    assert!(r["value"].as_str().unwrap().starts_with("(Ok "), "{r}");
    assert!(r.get("notes").is_none(), "{r}");
    let r = f.eval("(cwd)");
    assert_eq!(
        r["value"],
        format!(
            "{:?}",
            std::env::current_dir().unwrap().display().to_string()
        ),
        "{r}"
    );
}

#[test]
fn debug_eval_cannot_reach_files() {
    // `debug_eval` runs no io at all, so its sub-runs never reach the file builtins.
    let f = fx(false);
    let r = f.ok("debug_start", json!({ "expr": "(+ 1 2)" }));
    let id = r["session"].clone();
    let ds = f
        .call(
            "debug_eval",
            json!({ "session": id, "frame": 0, "expr": "(read-file \"/etc/hosts\")" }),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "debug.eval_effect", "{ds:#?}");
}

#[test]
fn two_images_in_one_directory_have_two_logs() {
    let tmp = tempfile::Builder::new()
        .prefix("alang-two-logs-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
    std::fs::write(dir.join("interactions.jsonl"), "stale\n").unwrap();
    for name in ["a.alang", "b.alang"] {
        let w = Worker::open(dir.join(name)).unwrap();
        let r: Reply = w.call_blocking(|st| tools::dispatch(st, "ls", json!({})));
        r.unwrap();
    }
    assert!(dir.join("a.alang.interactions.jsonl").is_file());
    assert!(dir.join("b.alang.interactions.jsonl").is_file());
    assert_eq!(
        std::fs::read_to_string(dir.join("interactions.jsonl")).unwrap(),
        "stale\n"
    );
}

#[test]
fn the_log_of_an_image_opened_through_a_symlink_is_protected() {
    let tmp = tempfile::Builder::new()
        .prefix("alang-link-log-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
    drop(Worker::open(dir.join("code.db")).unwrap());
    std::os::unix::fs::symlink(dir.join("code.db"), dir.join("link.db")).unwrap();
    let w = Worker::open(dir.join("link.db")).unwrap();
    let r: Reply = w.call_blocking(|st| {
        tools::dispatch(
            st,
            "eval",
            json!({ "expr": "(write-file \"x\" \"link.db.interactions.jsonl\")" }),
        )
    });
    assert_protected(&r.unwrap(), "link.db.interactions.jsonl");
}

/// The interaction log's lines, parsed.
fn log_lines(f: &Fx) -> (String, Vec<Value>) {
    let log = std::fs::read_to_string(alang_mcp::log::path(&f.dir.path().join("code.db"))).unwrap();
    let lines = log
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    (log, lines)
}

/// The log lines of `tool`, in order.
fn lines_of<'a>(lines: &'a [Value], tool: &str) -> Vec<&'a Value> {
    lines.iter().filter(|l| l["tool"] == tool).collect()
}

#[test]
fn env_var_results_are_redacted_in_the_log() {
    let secret = std::env::var("PATH").expect("PATH is set");
    let f = fx(false);
    let r = f.eval("(env-var \"PATH\")");
    assert_eq!(
        r["value"],
        format!("(Some {secret:?})"),
        "reply is not redacted: {r}"
    );
    // An unset variable reads nothing.
    let r = f.eval("(env-var \"ALANG_SURELY_UNSET_VARIABLE\")");
    assert_eq!(r["value"], "(None)", "{r}");
    f.eval("(+ 1 2)");
    let (log, lines) = log_lines(&f);
    assert!(!log.contains(&secret), "{log}");
    let evals = lines_of(&lines, "eval");
    assert_eq!(evals.len(), 3, "{log}");
    assert_eq!(
        evals[0]["result"],
        json!({ "redacted": "env-var" }),
        "{log}"
    );
    assert_eq!(evals[0]["input"]["expr"], "(env-var \"PATH\")");
    assert_eq!(evals[0]["errors"], json!([]));
    assert!(evals[0]["seq"].is_u64() && evals[0]["duration_ms"].is_u64());
    assert_eq!(evals[1]["result"]["value"], "(None)", "{log}");
    assert_eq!(evals[2]["result"]["value"], "3", "{log}");
}

#[test]
fn the_redaction_flag_resets_per_call() {
    // A tool that runs no code, right after a redacted eval, logs its result.
    let f = fx(false);
    f.eval("(env-var \"PATH\")");
    f.ok("typeof", json!({ "expr": "(+ 1 2)" }));
    f.ok("ls", json!({}));
    let (log, lines) = log_lines(&f);
    let redacted = json!({ "redacted": "env-var" });
    assert_eq!(lines_of(&lines, "eval")[0]["result"], redacted, "{log}");
    let t = lines_of(&lines, "typeof")[0];
    assert!(t["result"].is_object() && t["result"] != redacted, "{log}");
    let l = lines_of(&lines, "ls")[0];
    assert!(l["result"].is_object() && l["result"] != redacted, "{log}");
}

#[test]
fn env_var_results_are_redacted_with_allow_fs() {
    let secret = std::env::var("PATH").expect("PATH is set");
    let f = fx(true);
    f.eval("(env-var \"PATH\")");
    let (log, lines) = log_lines(&f);
    assert!(!log.contains(&secret), "{log}");
    assert_eq!(
        lines_of(&lines, "eval")[0]["result"],
        json!({ "redacted": "env-var" })
    );
}

#[test]
fn a_debug_session_stays_redacted_once_it_read_an_env_var() {
    let secret = std::env::var("PATH").expect("PATH is set");
    // `debug_frames` shortens long values, so the checks look for the start of it.
    let start: String = secret.chars().take(24).collect();
    let f = fx(false);
    f.ok("define", json!({ "source": "(def g (fn (n) (* n 2)))" }));
    let r = f.ok(
        "debug_start",
        json!({ "expr": "(let ((h (env-var \"PATH\")) (r (g 1))) h)" }),
    );
    let id = r["session"].clone();
    // Paused before the read: nothing to redact yet.
    f.ok("debug_break", json!({ "path": "g" }));
    let r = f.ok("debug_step", json!({ "session": id, "mode": "continue" }));
    assert!(
        r["location"]["at"].as_str().unwrap().starts_with("in g"),
        "{r}"
    );
    let fr = f.ok("debug_frames", json!({ "session": id }));
    assert!(
        fr.to_string().contains(&start),
        "reply is not redacted: {fr}"
    );
    let v = f.ok(
        "debug_eval",
        json!({ "session": id, "frame": 1, "expr": "h" }),
    );
    assert_eq!(v["value"], format!("(Some {secret:?})"), "{v}");
    f.ok("debug_unbreak", json!({ "id": 1 }));
    f.ok("debug_end", json!({ "session": id }));
    // Another session, and a plain eval, are not redacted.
    let r = f.ok("debug_start", json!({ "expr": "(+ 1 2)" }));
    let other = r["session"].clone();
    f.ok("debug_frames", json!({ "session": other }));
    f.eval("(+ 1 2)");

    let (log, lines) = log_lines(&f);
    assert!(!log.contains(&start), "{log}");
    let redacted = json!({ "redacted": "env-var" });
    let starts = lines_of(&lines, "debug_start");
    assert_eq!(starts.len(), 2, "{log}");
    assert!(starts[0]["result"]["session"].is_u64(), "{log}");
    assert!(starts[1]["result"]["session"].is_u64(), "{log}");
    // Breakpoints are the server's, not the session's: nothing of its run to redact.
    assert_eq!(
        lines_of(&lines, "debug_break")[0]["result"]["id"],
        1,
        "{log}"
    );
    assert_eq!(
        lines_of(&lines, "debug_unbreak")[0]["result"]["removed"],
        true,
        "{log}"
    );
    assert_eq!(
        lines_of(&lines, "debug_step")[0]["result"],
        redacted,
        "{log}"
    );
    let frames = lines_of(&lines, "debug_frames");
    assert_eq!(frames[0]["result"], redacted, "{log}");
    assert!(frames[1]["result"]["tasks"].is_array(), "{log}");
    let evals = lines_of(&lines, "debug_eval");
    assert_eq!(evals[0]["result"], redacted, "{log}");
    assert_eq!(evals[0]["input"]["expr"], "h", "{log}");
    assert_eq!(
        lines_of(&lines, "debug_end")[0]["result"],
        redacted,
        "{log}"
    );
    assert_eq!(lines_of(&lines, "eval")[0]["result"]["value"], "3", "{log}");
}

/// A scratch dir apart from the image's: paths under it are outside the codebase's directory.
fn outside_dir() -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix("alang-f1-out-")
        .tempdir()
        .unwrap()
}

#[test]
fn build_output_must_be_under_the_image_directory() {
    let f = fx(false);
    f.ok(
        "define",
        json!({ "source": "(def main (fn () (println \"hi\")))" }),
    );
    let out = outside_dir();
    let outside = out.path().join("out");
    let ds = f
        .call(
            "build",
            json!({ "main": "main", "output": outside.display().to_string() }),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "build.bad_output");
    assert!(
        ds[0].message.contains("outside the codebase's directory"),
        "{ds:#?}"
    );
    assert!(ds[0].hint.as_deref().unwrap().contains("--allow-fs"));
    assert!(!outside.exists());
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping the build half");
        return;
    }
    let r = f.ok("build", json!({ "main": "main", "output": "hi-bin" }));
    let bin = r["binary"].as_str().unwrap();
    assert!(bin.ends_with("hi-bin"));
    assert!(std::path::Path::new(bin).exists());
}

#[test]
fn allow_fs_builds_outside_but_never_onto_the_image() {
    let f = fx(true);
    f.ok(
        "define",
        json!({ "source": "(def main (fn () (println \"hi\")))" }),
    );
    let ds = f
        .call("build", json!({ "main": "main", "output": "code.db" }))
        .unwrap_err();
    assert_eq!(ds[0].code, "build.bad_output");
    assert!(ds[0].message.contains("belongs to the codebase"), "{ds:#?}");
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping the build half");
        return;
    }
    let out = outside_dir();
    let outside = out.path().join("out.allowed");
    let r = f.ok(
        "build",
        json!({ "main": "main", "output": outside.display().to_string() }),
    );
    assert!(r["binary"].as_str().unwrap().ends_with("allowed"));
}

/// A directory under `base` that holds the export marker.
fn export_dir(base: &std::path::Path) -> PathBuf {
    let d = base.join("exported");
    std::fs::create_dir_all(&d).unwrap();
    std::fs::write(d.join(".alang-export"), "").unwrap();
    d
}

fn refused_with(f: &Fx, output: String, text: &str) {
    f.ok(
        "define",
        json!({ "source": "(def main (fn () (println \"hi\")))" }),
    );
    let ds = f
        .call("build", json!({ "main": "main", "output": output }))
        .unwrap_err();
    assert_eq!(ds[0].code, "build.bad_output");
    assert!(ds[0].message.contains(text), "{ds:#?}");
}

#[test]
fn build_into_an_export_directory_is_refused() {
    for allow in [false, true] {
        let f = fx(allow);
        let d = export_dir(f.dir.path());
        refused_with(
            &f,
            d.join("bin").display().to_string(),
            "belongs to the codebase",
        );
    }
}

#[test]
fn build_into_a_missing_directory_is_refused() {
    let f = fx(false);
    refused_with(&f, "nodir/x".into(), "its directory does not exist");
}
