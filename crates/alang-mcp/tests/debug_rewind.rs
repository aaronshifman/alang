//! Snapshots and rewinds over MCP (D2b Task 8): `debug_snapshot`, `debug_snapshots`,
//! `debug_rewind` and `debug_drop`, called through `tools::dispatch` on the worker as the server
//! does. Every call is bounded by `WAIT`.
#![allow(clippy::result_large_err)]

use std::time::Duration;

use alang_mcp::{Reply, Worker, tools};
use alang_syntax::Diagnostic;
use serde_json::{Value, json};

/// The longest any call may take before the test fails instead of hanging.
const WAIT: Duration = Duration::from_secs(120);

/// A fresh codebase in a temporary directory, removed when dropped.
struct Fx {
    w: Worker,
    _dir: tempfile::TempDir,
}

fn fx(defs: &str) -> Fx {
    let dir = tempfile::Builder::new()
        .prefix("alang-mcp-rewind-")
        .tempdir()
        .unwrap();
    let w = Worker::open(dir.path().join("code.db")).unwrap();
    let f = Fx { w, _dir: dir };
    if !defs.is_empty() {
        f.ok("define", json!({ "source": defs }));
    }
    f
}

impl Fx {
    /// `tool` through the worker, failing the test after `WAIT` instead of hanging.
    fn call_within(&self, tool: &str, input: Value) -> Reply {
        let (w, tool) = (self.w.clone(), tool.to_string());
        let (tx, rx) = std::sync::mpsc::channel();
        let name = tool.clone();
        std::thread::spawn(move || {
            let _ = tx.send(w.call_blocking(move |st| tools::dispatch(st, &tool, input)));
        });
        rx.recv_timeout(WAIT)
            .unwrap_or_else(|_| panic!("{name} took longer than {WAIT:?}"))
    }

    fn ok(&self, tool: &str, input: Value) -> Value {
        self.call_within(tool, input)
            .unwrap_or_else(|ds| panic!("{tool}: {ds:#?}"))
    }

    /// The first error of a call expected to fail.
    fn err(&self, tool: &str, input: Value) -> Diagnostic {
        match self.call_within(tool, input) {
            Ok(v) => panic!("{tool}: expected an error, got {v}"),
            Err(ds) => ds.into_iter().next().expect("an error"),
        }
    }

    fn start(&self, expr: &str) -> u64 {
        let r = self.ok("debug_start", json!({ "expr": expr }));
        r["session"].as_u64().unwrap_or_else(|| panic!("{r}"))
    }

    fn step(&self, id: u64, mode: &str) -> Value {
        self.ok("debug_step", json!({ "session": id, "mode": mode }))
    }

    fn snapshot(&self, id: u64, name: Option<&str>) -> Reply {
        let mut input = json!({ "session": id });
        if let Some(n) = name {
            input["name"] = json!(n);
        }
        self.call_within("debug_snapshot", input)
    }

    fn rewind(&self, id: u64, name: &str) -> Reply {
        self.call_within("debug_rewind", json!({ "session": id, "snapshot": name }))
    }
}

const DEFS: &str = "(def g (fn (n) (* n 2)))
(def f (fn (x) (let ((y (+ x 1))) (+ 0 (g y)))))
(def loud (fn (x) (let ((u (println \"hi\"))) (* x 2))))
(def boom (fn (x) (/ 10 x)))
(def bad (fn (u) (scope (fn (s) (let ((a (spawn (fn () (/ 1 0)) s))) (await a))))))";

/// A snapshot keeps a session open after its program ends; rewinding returns to the snapshot's
/// stop, frames work there, and the run gives the same value again (B13).
#[test]
fn a_rewind_after_the_end_returns_to_the_snapshot() {
    let f = fx(DEFS);
    let id = f.start("(+ 0 (f 5))");
    f.ok("debug_break", json!({ "path": "g" }));
    let at = f.step(id, "continue");
    assert_eq!(at["location"]["at"], "in g: (* n 2)", "{at}");
    let s = f.snapshot(id, None).unwrap();
    assert_eq!(s["snapshot"], "s1", "{s}");
    assert!(s["steps"].as_u64().unwrap() > 0, "{s}");
    assert_eq!(s["tasks"], 1, "{s}");
    assert_eq!(s.as_object().unwrap().len(), 3, "{s}");
    let end = f.step(id, "continue");
    assert_eq!(end["value"], "12", "{end}");
    assert_eq!(end["ended"], true, "{end}");
    assert_eq!(end["snapshots"], json!(["s1"]), "{end}");

    // Calls that need a live run say how to get one back.
    for (tool, input) in [
        ("debug_step", json!({ "session": id, "mode": "step" })),
        ("debug_frames", json!({ "session": id })),
        (
            "debug_eval",
            json!({ "session": id, "frame": 0, "expr": "1" }),
        ),
        ("debug_watch", json!({ "session": id, "expr": "1" })),
        ("debug_snapshot", json!({ "session": id })),
    ] {
        let e = f.err(tool, input);
        assert_eq!(e.code, "debug.ended", "{tool}: {e:?}");
        assert!(e.message.contains("its program finished"), "{tool}: {e:?}");
        let hint = e.hint.unwrap_or_default();
        assert!(
            hint.contains("`debug_rewind {session, snapshot}`") && hint.contains("s1"),
            "{tool}: {hint}"
        );
    }

    // Making room for another session does not retire it as finished.
    f.start("(f 1)");
    let r = f.rewind(id, "s1").unwrap();
    assert_eq!(r["rewound"], "s1", "{r}");
    assert_eq!(r["location"], at["location"], "{r}");
    assert!(r.get("diverged").is_none() && r.get("io").is_none(), "{r}");
    assert!(r.get("ended").is_none(), "{r}");
    let fr = f.ok("debug_frames", json!({ "session": id }));
    assert_eq!(
        fr["tasks"][0]["frames"][0]["locals"],
        json!([{"name": "n", "value": "6"}]),
        "{fr}"
    );
    let end = f.step(id, "continue");
    assert_eq!(end["value"], "12", "{end}");
    // The snapshot is kept: it can be rewound to again.
    assert_eq!(
        f.rewind(id, "s1").unwrap()["location"],
        at["location"],
        "rewinding twice"
    );
}

/// `debug_snapshots` lists each snapshot with the io since it; rewinding past a print diverges
/// the session and says what ran (A8, B9).
#[test]
fn rewinding_past_a_print_diverges() {
    let f = fx(DEFS);
    let id = f.start("(loud 3)");
    let s = f.snapshot(id, Some("before")).unwrap();
    assert_eq!(s["snapshot"], "before", "{s}");
    let list = f.ok("debug_snapshots", json!({ "session": id }));
    assert_eq!(list["diverged"], false, "{list}");
    assert_eq!(list["snapshots"][0]["io_since"], 0, "{list}");
    let end = f.step(id, "continue");
    assert_eq!(end["stdout"], "hi\n", "{end}");
    assert_eq!(end["value"], "6", "{end}");
    let list = f.ok("debug_snapshots", json!({ "session": id }));
    assert_eq!(
        list,
        json!({
            "snapshots": [{
                "name": "before",
                "steps": s["steps"],
                "tasks": s["tasks"],
                "io_since": 1,
            }],
            "diverged": false,
        })
    );
    let r = f.rewind(id, "before").unwrap();
    assert_eq!(r["diverged"], true, "{r}");
    assert_eq!(
        r["io"],
        json!([{ "kind": "console", "op": "print", "write": true }]),
        "{r}"
    );
    assert!(r.get("io_dropped").is_none(), "{r}");
    let list = f.ok("debug_snapshots", json!({ "session": id }));
    assert_eq!(list["diverged"], true, "{list}");
    // The print runs again.
    let end = f.step(id, "continue");
    assert_eq!(end["stdout"], "hi\n", "{end}");
}

/// A dropped snapshot is gone (`debug.no_snapshot`, naming the others); dropping an unknown
/// one says so.
#[test]
fn a_dropped_snapshot_can_not_be_rewound_to() {
    let f = fx(DEFS);
    let id = f.start("(f 2)");
    f.snapshot(id, None).unwrap();
    f.snapshot(id, None).unwrap();
    assert_eq!(
        f.ok("debug_drop", json!({ "session": id, "snapshot": "s1" })),
        json!({ "dropped": true })
    );
    assert_eq!(
        f.ok("debug_drop", json!({ "session": id, "snapshot": "s1" })),
        json!({ "dropped": false })
    );
    let e = f.rewind(id, "s1").unwrap_err();
    assert_eq!(e[0].code, "debug.no_snapshot", "{e:?}");
    assert!(e[0].hint.as_deref().unwrap_or("").contains("s2"), "{e:?}");
}

/// Dropping the last snapshot of a session whose program finished ends it (B13).
#[test]
fn dropping_the_last_snapshot_of_a_finished_session_retires_it() {
    let f = fx(DEFS);
    let id = f.start("(f 2)");
    f.snapshot(id, None).unwrap();
    assert_eq!(f.step(id, "continue")["ended"], true);
    assert_eq!(
        f.ok("debug_drop", json!({ "session": id, "snapshot": "s1" })),
        json!({ "dropped": true })
    );
    let e = f.err("debug_step", json!({ "session": id, "mode": "step" }));
    assert_eq!(e.code, "debug.ended", "{e:?}");
    assert!(e.message.contains("its program finished"), "{e:?}");
    assert!(!e.hint.unwrap_or_default().contains("debug_rewind"));
    assert_eq!(
        f.err("debug_snapshots", json!({ "session": id })).code,
        "debug.ended"
    );
}

/// At most 32 snapshots per session; the refusal says to drop one (A7, B6).
#[test]
fn the_snapshot_cap_refuses_the_33rd() {
    let f = fx(DEFS);
    let id = f.start("(f 2)");
    for i in 1..=32 {
        assert_eq!(f.snapshot(id, None).unwrap()["snapshot"], format!("s{i}"));
    }
    let e = f.snapshot(id, None).unwrap_err();
    assert_eq!(e[0].code, "debug.snapshot_cap", "{e:?}");
    assert!(
        e[0].hint.as_deref().unwrap_or("").contains("debug_drop"),
        "{e:?}"
    );
    f.ok("debug_drop", json!({ "session": id, "snapshot": "s7" }));
    assert_eq!(f.snapshot(id, None).unwrap()["snapshot"], "s33");
}

/// A fault stop can't be snapshotted (B1), a final one neither.
#[test]
fn a_fault_stop_can_not_be_snapshotted() {
    let f = fx(DEFS);
    let id = f.start("(bad unit)");
    let r = f.step(id, "continue");
    assert_eq!(r["final"], false, "{r}");
    assert_eq!(
        f.snapshot(id, None).unwrap_err()[0].code,
        "debug.snapshot_here"
    );
    let id = f.start("(boom 0)");
    let r = f.step(id, "continue");
    assert_eq!(r["final"], true, "{r}");
    assert!(r.get("ended").is_none(), "{r}");
    assert_eq!(
        f.snapshot(id, None).unwrap_err()[0].code,
        "debug.snapshot_here"
    );
}

/// Names are checked (`mcp.bad_params`) and unique per session (`debug.snapshot_exists`).
#[test]
fn snapshot_names_are_checked_and_unique() {
    let f = fx(DEFS);
    let id = f.start("(f 2)");
    for bad in ["a b", "", "x/y"] {
        assert_eq!(
            f.snapshot(id, Some(bad)).unwrap_err()[0].code,
            "mcp.bad_params",
            "{bad:?}"
        );
    }
    f.snapshot(id, Some("x")).unwrap();
    let e = f.snapshot(id, Some("x")).unwrap_err();
    assert_eq!(e[0].code, "debug.snapshot_exists", "{e:?}");
    // Another session's names are its own.
    let other = f.start("(f 3)");
    assert_eq!(f.snapshot(other, Some("x")).unwrap()["snapshot"], "x");
    // A session can't rewind to a name only another one has.
    let e = f.rewind(id, "s1").unwrap_err();
    assert_eq!(e[0].code, "debug.no_snapshot", "{e:?}");
}
