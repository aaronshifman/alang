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
