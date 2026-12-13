//! Snapshots, rewinds and forks over MCP (D2b Tasks 8 and 9): `debug_snapshot`,
//! `debug_snapshots`, `debug_rewind`, `debug_drop` and `debug_fork`, called through
//! `tools::dispatch` on the worker as the server does. Every call is bounded by `WAIT`.
#![allow(clippy::result_large_err)]

use std::time::{Duration, Instant};

use alang_interp::Halt;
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

    /// `tool` routed as the server routes it, with the request's `halt`, failing the test after
    /// `WAIT` instead of hanging.
    fn route_within(&self, tool: &str, input: Value, halt: Halt) -> Reply {
        let (w, tool) = (self.w.clone(), tool.to_string());
        let (tx, rx) = std::sync::mpsc::channel();
        let name = tool.clone();
        std::thread::spawn(move || {
            let _ = tx.send(w.request_blocking(move |st| tools::route(st, &tool, input, halt)));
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

    fn fork(&self, id: u64, name: &str, set: Option<Value>) -> Reply {
        let mut input = json!({ "session": id, "snapshot": name });
        if let Some(set) = set {
            input["set"] = set;
        }
        self.call_within("debug_fork", input)
    }

    /// Waits until a session's run holds an eval slot (it holds one only while it runs).
    fn wait_running(&self) {
        let deadline = Instant::now() + WAIT;
        loop {
            let (w, (tx, rx)) = (self.w.clone(), std::sync::mpsc::channel());
            std::thread::spawn(move || {
                let _ = tx.send(w.call_blocking(|st| Ok(json!(st.pool.slots().running()))));
            });
            let running = rx.recv_timeout(WAIT).expect("the worker answers").unwrap();
            if running.as_u64().unwrap() >= 1 {
                return;
            }
            assert!(Instant::now() < deadline, "the step never ran");
            std::thread::sleep(Duration::from_millis(10));
        }
    }
}

const DEFS: &str = "(def g (fn (n) (* n 2)))
(def f (fn (x) (let ((y (+ x 1))) (+ 0 (g y)))))
(def loud (fn (x) (let ((u (println \"hi\"))) (* x 2))))
(def boom (fn (x) (/ 10 x)))
(def bad (fn (u) (scope (fn (s) (let ((a (spawn (fn () (/ 1 0)) s))) (await a))))))
(def noisy (fn (u) (let ((a (write-file \"x\" \"out.txt\")) (b (print \"a\")) (c (print \"b\"))) 1)))
(def tri (fn (x) (* x 3)))
(def mix (fn (a b) (- (* a 10) b)))
(def spin (fn (n) (spin (+ n 1))))";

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
    // No snapshots, so the final fault names none.
    assert!(r.get("snapshots").is_none(), "{r}");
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

/// The io list gives a file operation's path, and merges consecutive repeats with a count.
#[test]
fn the_io_list_has_targets_and_counts() {
    let f = fx(DEFS);
    let id = f.start("(noisy unit)");
    f.snapshot(id, None).unwrap();
    let end = f.step(id, "continue");
    assert_eq!(end["value"], "1", "{end}");
    let r = f.rewind(id, "s1").unwrap();
    assert_eq!(
        r["io"],
        json!([
            { "kind": "file", "op": "write-file", "target": "out.txt", "write": true },
            { "kind": "console", "op": "print", "write": true, "count": 2 },
        ]),
        "{r}"
    );
    let list = f.ok("debug_snapshots", json!({ "session": id }));
    assert_eq!(list["snapshots"][0]["io_since"], 3, "{list}");
}

/// A cancelled `debug_snapshot` keeps nothing: its reply, naming the snapshot, was dropped.
#[test]
fn a_cancelled_snapshot_is_not_kept() {
    let f = fx(DEFS);
    let id = f.start("(f 2)");
    let h = Halt::new();
    h.request();
    let e = f
        .route_within("debug_snapshot", json!({ "session": id }), h)
        .unwrap_err();
    assert_eq!(e[0].code, "mcp.cancelled", "{e:?}");
    let list = f.ok("debug_snapshots", json!({ "session": id }));
    assert_eq!(list["snapshots"], json!([]), "{list}");
}

/// Snapshots don't keep a session from being evicted as the least recently used (A12).
#[test]
fn a_session_with_snapshots_is_still_evicted() {
    let f = fx(DEFS);
    let id = f.start("(f 2)");
    f.snapshot(id, None).unwrap();
    for i in 0..4 {
        f.start(&format!("(f {i})"));
    }
    let e = f.rewind(id, "s1").unwrap_err();
    assert_eq!(e[0].code, "debug.ended", "{e:?}");
    assert!(e[0].message.contains("to make room"), "{e:?}");
}

/// A change to the codebase makes a session with snapshots stale, as any other.
#[test]
fn a_change_makes_a_session_with_snapshots_stale() {
    let f = fx(DEFS);
    let id = f.start("(f 2)");
    f.snapshot(id, None).unwrap();
    f.ok("define", json!({ "source": "(def h 1)" }));
    assert_eq!(f.rewind(id, "s1").unwrap_err()[0].code, "debug.stale");
    let e = f.err("debug_snapshots", json!({ "session": id }));
    assert_eq!(e.code, "debug.ended", "{e:?}");
    assert!(e.message.contains("the codebase changed"), "{e:?}");
}

/// At a final fault the session can't step, and says to rewind; a rewind runs it again.
#[test]
fn a_final_fault_rewinds() {
    let f = fx(DEFS);
    let id = f.start("(boom 0)");
    let first = f.snapshot(id, None).unwrap();
    assert_eq!(first["snapshot"], "s1");
    let r = f.step(id, "continue");
    assert_eq!(r["final"], true, "{r}");
    assert!(r.get("ended").is_none(), "{r}");
    assert_eq!(r["snapshots"], json!(["s1"]), "{r}");
    let e = f.err("debug_step", json!({ "session": id, "mode": "step" }));
    assert_eq!(e.code, "debug.ended", "{e:?}");
    assert!(e.message.contains("final fault"), "{e:?}");
    let hint = e.hint.unwrap_or_default();
    assert!(
        hint.contains("debug_rewind") && hint.contains("s1"),
        "{hint}"
    );
    let r = f.rewind(id, "s1").unwrap();
    assert_eq!(r["location"]["at"], "in expr: (boom 0)", "{r}");
    let r = f.step(id, "continue");
    assert_eq!(r["fault"]["code"], "eval.div_by_zero", "{r}");
}

/// A change doesn't alter a run in progress: a step running when a definition lands replies
/// as usual (here: interrupted by its cancellation, not ended), and the session's next call
/// says it is stale.
#[test]
fn a_change_leaves_a_running_step_alone() {
    let f = fx("(def spin (fn (n) (spin (+ n 1))))");
    let r = f.ok(
        "debug_start",
        json!({ "expr": "(spin 0)", "max_steps": 1_000_000_000u64, "timeout_ms": 60000 }),
    );
    let id = r["session"].as_u64().unwrap();
    f.snapshot(id, None).unwrap();
    let h = Halt::new();
    let (w, halt) = (f.w.clone(), h.clone());
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let input = json!({ "session": id, "mode": "continue" });
        let _ = tx.send(w.request_blocking(move |st| tools::route(st, "debug_step", input, halt)));
    });
    f.wait_running();
    f.ok("define", json!({ "source": "(def h 1)" }));
    h.request();
    let r = rx
        .recv_timeout(WAIT)
        .expect("the step replies")
        .unwrap_or_else(|ds| panic!("{ds:?}"));
    assert_eq!(r["interrupted"], true, "{r}");
    assert!(r.get("ended").is_none(), "{r}");
    assert_eq!(
        f.err("debug_snapshots", json!({ "session": id })).code,
        "debug.stale"
    );
}

/// A fork with an override is a new session, paused where the snapshot was, that runs to the
/// new value; the parent runs on to the old one (A10, A13 (a)).
#[test]
fn a_fork_overrides_a_local_and_the_parent_keeps_its_own() {
    let f = fx(DEFS);
    let id = f.start("(+ 0 (tri 5))");
    f.ok("debug_break", json!({ "path": "tri" }));
    let at = f.step(id, "continue");
    assert!(
        at["location"]["at"].as_str().unwrap().starts_with("in tri"),
        "{at}"
    );
    f.snapshot(id, None).unwrap();
    let r = f.fork(id, "s1", Some(json!({ "x": "(+ 39 1)" }))).unwrap();
    let fork = r["session"].as_u64().unwrap();
    assert_ne!(fork, id, "{r}");
    assert_eq!(
        r["forked_from"],
        json!({ "session": id, "snapshot": "s1" }),
        "{r}"
    );
    assert_eq!(r["set"], json!({ "x": "40" }), "{r}");
    assert_eq!(r["location"], at["location"], "{r}");
    assert!(r.get("diverged").is_none() && r.get("io").is_none(), "{r}");
    let fr = f.ok("debug_frames", json!({ "session": fork }));
    assert_eq!(
        fr["tasks"][0]["frames"][0]["locals"],
        json!([{"name": "x", "value": "40"}]),
        "{fr}"
    );
    // The fork starts with no snapshots of its own.
    let list = f.ok("debug_snapshots", json!({ "session": fork }));
    assert_eq!(list, json!({ "snapshots": [], "diverged": false }));
    assert_eq!(f.step(fork, "continue")["value"], "120");
    assert_eq!(f.step(id, "continue")["value"], "15");
    // Without `set`, the fork is the snapshot as it was.
    let r = f.fork(id, "s1", None).unwrap();
    assert!(r.get("set").is_none(), "{r}");
    let plain = r["session"].as_u64().unwrap();
    assert_eq!(f.step(plain, "continue")["value"], "15");
}

/// An override of another type is refused (`debug.set_type`), and no fork is left behind; an
/// unknown local is `debug.set_local`.
#[test]
fn a_wrong_typed_override_leaves_no_fork() {
    let f = fx(DEFS);
    let id = f.start("(+ 0 (tri 5))");
    f.ok("debug_break", json!({ "path": "tri" }));
    f.step(id, "continue");
    f.snapshot(id, None).unwrap();
    let e = f.fork(id, "s1", Some(json!({ "x": "\"a\"" }))).unwrap_err();
    assert_eq!(e[0].code, "debug.set_type", "{e:?}");
    assert!(
        e[0].message.contains("Int") && e[0].message.contains("String"),
        "{e:?}"
    );
    // The would-be fork (the next id) was ended at once.
    let e2 = f.err("debug_snapshots", json!({ "session": id + 1 }));
    assert_eq!(e2.code, "debug.ended", "{e2:?}");
    assert!(e2.message.contains("refused"), "{e2:?}");
    let e = f.fork(id, "s1", Some(json!({ "nope": "1" }))).unwrap_err();
    assert_eq!(e[0].code, "debug.set_local", "{e:?}");
    assert_eq!(
        f.err("debug_snapshots", json!({ "session": id + 2 })).code,
        "debug.ended"
    );
    // Unknown snapshots and bad names are refused before any fork is made.
    let e = f.fork(id, "s9", None).unwrap_err();
    assert_eq!(e[0].code, "debug.no_snapshot", "{e:?}");
    let e = f.fork(id, "a b", None).unwrap_err();
    assert_eq!(e[0].code, "mcp.bad_params", "{e:?}");
    // The parent is untouched.
    assert_eq!(f.step(id, "continue")["value"], "15");
}

/// The server's breakpoints apply to a fork, also one set after the snapshot (A10).
#[test]
fn a_server_breakpoint_stops_a_fork() {
    let f = fx(DEFS);
    let id = f.start("(+ 0 (f 5))");
    f.snapshot(id, None).unwrap();
    f.ok("debug_break", json!({ "path": "g" }));
    let fork = f.fork(id, "s1", None).unwrap()["session"].as_u64().unwrap();
    let r = f.step(fork, "continue");
    assert_eq!(r["location"]["at"], "in g: (* n 2)", "{r}");
    assert_eq!(r["breakpoint"]["id"], 1, "{r}");
}

/// A parent that did io since the snapshot: the fork's reply says so and lists it, and the
/// fork's `debug_snapshots` says it is diverged (B9).
#[test]
fn a_fork_after_io_is_diverged() {
    let f = fx(DEFS);
    let id = f.start("(loud 3)");
    f.snapshot(id, None).unwrap();
    let end = f.step(id, "continue");
    assert_eq!(end["stdout"], "hi\n", "{end}");
    let r = f.fork(id, "s1", None).unwrap();
    assert_eq!(r["diverged"], true, "{r}");
    assert_eq!(
        r["io"],
        json!([{ "kind": "console", "op": "print", "write": true }]),
        "{r}"
    );
    let fork = r["session"].as_u64().unwrap();
    let list = f.ok("debug_snapshots", json!({ "session": fork }));
    assert_eq!(list["diverged"], true, "{list}");
    // The parent did not diverge: it was not rewound.
    let list = f.ok("debug_snapshots", json!({ "session": id }));
    assert_eq!(list["diverged"], false, "{list}");
    let end = f.step(fork, "continue");
    assert_eq!(end["stdout"], "hi\n", "{end}");
    assert_eq!(end["value"], "6", "{end}");
}

/// A fork has none of the parent's sockets: using one faults (A9, B8).
#[test]
fn a_fork_using_the_parents_socket_faults() {
    let f = fx(
        "(def ok (fn (r) (match r ((Ok x) x) ((Err e) (panic (show e))))))
(def port-of (fn (l) (match (listener-addr l) ((Pair h p) p))))
(def mark (fn (u) u))",
    );
    let id = f
        .start("(let ((l (ok (tcp-listen \"127.0.0.1\" 0)))) (let ((u (mark unit))) (port-of l)))");
    f.ok("debug_break", json!({ "path": "mark" }));
    let at = f.step(id, "continue");
    assert!(
        at["location"]["at"]
            .as_str()
            .unwrap()
            .starts_with("in mark"),
        "{at}"
    );
    f.snapshot(id, None).unwrap();
    let r = f.fork(id, "s1", None).unwrap();
    let fork = r["session"].as_u64().unwrap();
    // The parent's listen ran before the snapshot: no io since it.
    assert!(r.get("diverged").is_none(), "{r}");
    let r = f.step(fork, "continue");
    assert_eq!(r["fault"]["code"], "debug.socket_in_fork", "{r}");
    let end = f.step(id, "continue");
    assert!(end["value"].as_str().is_some_and(|p| p != "0"), "{end}");
}

/// A fork reads only the parent's snapshots, so it works while the parent runs (B14).
#[test]
fn a_fork_works_while_the_parent_runs() {
    let f = fx("(def spin (fn (n) (spin (+ n 1))))");
    let r = f.ok(
        "debug_start",
        json!({ "expr": "(spin 0)", "max_steps": 1_000_000_000u64, "timeout_ms": 60000 }),
    );
    let id = r["session"].as_u64().unwrap();
    let first = r["location"].clone();
    f.snapshot(id, None).unwrap();
    let h = Halt::new();
    let (w, halt) = (f.w.clone(), h.clone());
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let input = json!({ "session": id, "mode": "continue" });
        let _ = tx.send(w.request_blocking(move |st| tools::route(st, "debug_step", input, halt)));
    });
    f.wait_running();
    let r = f.fork(id, "s1", None).unwrap();
    assert_eq!(r["location"], first, "{r}");
    let fork = r["session"].as_u64().unwrap();
    // The parent is still busy; the fork is not.
    assert_eq!(
        f.err("debug_frames", json!({ "session": id })).code,
        "debug.busy"
    );
    f.ok("debug_frames", json!({ "session": fork }));
    h.request();
    let r = rx
        .recv_timeout(WAIT)
        .expect("the step replies")
        .unwrap_or_else(|ds| panic!("{ds:?}"));
    assert_eq!(r["interrupted"], true, "{r}");
}

/// A cancelled `debug_fork` keeps no session: its reply, with the id, was dropped.
#[test]
fn a_cancelled_fork_is_not_kept() {
    let f = fx(DEFS);
    let id = f.start("(f 2)");
    f.snapshot(id, None).unwrap();
    let h = Halt::new();
    h.request();
    let r = f
        .route_within("debug_fork", json!({ "session": id, "snapshot": "s1" }), h)
        .unwrap();
    assert_eq!(r["ended"], true, "{r}");
    let fork = r["session"].as_u64().unwrap();
    let e = f.err("debug_snapshots", json!({ "session": fork }));
    assert_eq!(e.code, "debug.ended", "{e:?}");
    assert!(e.message.contains("cancelled"), "{e:?}");
}

/// A fork of a session that read an env var is redacted in the log (F1 spec §6): its heap may
/// hold what the parent read.
#[test]
fn a_fork_of_a_session_that_read_an_env_var_is_redacted() {
    let secret = std::env::var("PATH").expect("PATH is set");
    let f = fx(DEFS);
    let id = f.start("(let ((h (env-var \"PATH\")) (r (g 1))) h)");
    f.ok("debug_break", json!({ "path": "g" }));
    f.step(id, "continue");
    f.snapshot(id, None).unwrap();
    let r = f.fork(id, "s1", None).unwrap();
    let fork = r["session"].as_u64().unwrap();
    let fr = f.ok("debug_frames", json!({ "session": fork }));
    let start: String = secret.chars().take(24).collect();
    assert!(fr.to_string().contains(&start), "{fr}");
    let log =
        std::fs::read_to_string(alang_mcp::log::path(&f._dir.path().join("code.db"))).unwrap();
    assert!(!log.contains(&start), "{log}");
    let redacted = json!({ "redacted": "env-var" });
    let lines: Vec<Value> = log
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let of = |tool: &str| -> Vec<Value> {
        lines
            .iter()
            .filter(|l| l["tool"] == tool)
            .cloned()
            .collect()
    };
    assert_eq!(of("debug_fork")[0]["result"], redacted, "{log}");
    assert_eq!(of("debug_frames")[0]["result"], redacted, "{log}");
}

/// Overrides are simultaneous (B10): each sees the snapshot's locals, so `b` gets the old `a`.
#[test]
fn a_forks_overrides_see_the_snapshots_locals() {
    let f = fx(DEFS);
    let id = f.start("(+ 0 (mix 5 7))");
    f.ok("debug_break", json!({ "path": "mix" }));
    f.step(id, "continue");
    f.snapshot(id, None).unwrap();
    let r = f
        .fork(id, "s1", Some(json!({ "a": "1", "b": "a" })))
        .unwrap();
    assert_eq!(r["set"], json!({ "a": "1", "b": "5" }), "{r}");
    let fork = r["session"].as_u64().unwrap();
    assert_eq!(f.step(fork, "continue")["value"], "5");
    assert_eq!(f.step(id, "continue")["value"], "43");
}

/// A fork whose override never ends, and how it is stopped.
enum Stopping {
    /// The request is cancelled.
    Cancel,
    /// The would-be fork is ended with `debug_end`.
    End,
}

/// A fork whose override runs forever, stopped while it runs: the reply comes, and the
/// would-be fork's id says it has ended, and why.
fn a_running_override_is_stopped(how: Stopping) {
    let f = fx(DEFS);
    let r = f.ok(
        "debug_start",
        json!({ "expr": "(+ 0 (tri 5))", "max_steps": 1_000_000_000u64, "timeout_ms": 60000 }),
    );
    let id = r["session"].as_u64().unwrap();
    f.ok("debug_break", json!({ "path": "tri" }));
    f.step(id, "continue");
    f.snapshot(id, None).unwrap();
    let h = Halt::new();
    let (w, halt) = (f.w.clone(), h.clone());
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let input = json!({ "session": id, "snapshot": "s1", "set": { "x": "(spin 0)" } });
        let _ = tx.send(w.request_blocking(move |st| tools::route(st, "debug_fork", input, halt)));
    });
    // The parent is paused: the slot taken is the override's.
    f.wait_running();
    let fork = id + 1;
    match how {
        Stopping::Cancel => h.request(),
        Stopping::End => {
            f.ok("debug_end", json!({ "session": fork }));
        }
    }
    let e = rx
        .recv_timeout(WAIT)
        .expect("the fork replies")
        .expect_err("a stopped override fails");
    assert_eq!(e[0].code, "eval.cancelled", "{e:?}");
    let e2 = f.err("debug_snapshots", json!({ "session": fork }));
    assert_eq!(e2.code, "debug.ended", "{e2:?}");
    match how {
        Stopping::Cancel => assert!(e2.message.contains("cancelled"), "{e2:?}"),
        Stopping::End => {
            assert!(e[0].message.contains("ended while this ran"), "{e:?}");
            assert!(e2.message.contains("debug_end"), "{e2:?}");
        }
    }
    // The parent is untouched.
    assert_eq!(f.step(id, "continue")["value"], "15");
}

#[test]
fn a_cancelled_fork_stops_its_running_override() {
    a_running_override_is_stopped(Stopping::Cancel);
}

#[test]
fn ending_a_fork_stops_its_running_override() {
    a_running_override_is_stopped(Stopping::End);
}
