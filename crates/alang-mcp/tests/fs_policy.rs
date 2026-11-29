//! The file policy of MCP runs (F1 spec §7): `eval` and debug sessions use only paths under
//! the image's directory unless the server runs with `--allow-fs`.
#![allow(clippy::result_large_err)]

use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use alang_mcp::{Options, Reply, Worker, tools};
use serde_json::{Value, json};

static N: AtomicUsize = AtomicUsize::new(0);

/// A fresh codebase in a temporary directory, removed when dropped.
struct Fx {
    dir: PathBuf,
    w: Worker,
}

impl Drop for Fx {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn fx(allow_fs: bool) -> Fx {
    let dir = std::env::temp_dir().join(format!(
        "alang-mcp-fs-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let w = Worker::open_with(
        dir.join("code.db"),
        Options {
            allow_fs,
            ..Default::default()
        },
    )
    .unwrap();
    Fx { dir, w }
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
    std::fs::write(f.dir.join("data.txt"), "hi").unwrap();
    let r = f.eval("(read-file \"data.txt\")");
    assert_eq!(r["value"], "(Ok \"hi\")", "{r}");
    assert!(r.get("notes").is_none(), "{r}");
    let r = f.eval("(read-file \"/etc/hosts\")");
    assert_eq!(r["value"], "(Err (Other \"not allowed\"))", "{r}");
    assert_eq!(r["notes"][0]["code"], "fs.not_allowed", "{r}");
    let r = f.eval("(cwd)");
    assert_eq!(
        r["value"],
        format!("{:?}", f.dir.canonicalize().unwrap().display().to_string()),
        "{r}"
    );
}

#[test]
fn walk_dir_stops_at_an_escaping_symlink() {
    let f = fx(false);
    std::fs::create_dir_all(f.dir.join("t/d")).unwrap();
    std::fs::write(f.dir.join("t/d/x"), "").unwrap();
    std::os::unix::fs::symlink("/etc", f.dir.join("t/zz")).unwrap();
    let r = f.eval("(use std.fs)\n(walk-dir \"t\")");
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
    std::fs::create_dir_all(f.dir.join("exp")).unwrap();
    std::fs::write(f.dir.join("exp/.alang-export"), "alang-export 2\n").unwrap();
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
    let dir = f.dir.canonicalize().unwrap();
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
    let db = f.dir.join("code.db");
    let r = f.eval(&format!(
        "(write-file \"x\" {:?})",
        db.display().to_string()
    ));
    assert_protected(&r, "code.db");
    assert_eq!(
        r["notes"][0]["hint"], "write elsewhere; `alang export` updates an export",
        "{r}"
    );
    let journal = f.dir.join("code.db-journal");
    let r = f.eval(&format!(
        "(write-file \"x\" {:?})",
        journal.display().to_string()
    ));
    assert_protected(&r, "code.db-journal");
    assert!(!journal.exists());
    // An export outside the image's directory is protected too.
    let exp = f.dir.with_extension("exp");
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
    let dir = std::env::temp_dir().join(format!("alang-two-logs-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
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
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn the_log_of_an_image_opened_through_a_symlink_is_protected() {
    let dir = std::env::temp_dir().join(format!("alang-link-log-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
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
    let _ = std::fs::remove_dir_all(&dir);
}
