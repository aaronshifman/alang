//! The debug session tools (debugger spec §3, plan Task 13), called through `tools::dispatch` on
//! the worker as the server does.
#![allow(clippy::result_large_err)]

use alang_mcp::{Reply, Worker, tools};
use serde_json::{Value, json};

/// A fresh codebase in a temporary directory, removed when dropped.
struct Fx {
    w: Worker,
    _dir: tempfile::TempDir,
}

fn fx(defs: &str) -> Fx {
    let dir = tempfile::Builder::new()
        .prefix("alang-mcp-debug-")
        .tempdir()
        .unwrap();
    let w = Worker::open(dir.path().join("code.db")).unwrap();
    // A generous check budget, so a slow machine never turns a verdict into `unchecked`.
    w.call_blocking(|st| {
        st.check_time = Some(std::time::Duration::from_secs(60));
        Ok(Value::Null)
    })
    .unwrap();
    let f = Fx { w, _dir: dir };
    if !defs.is_empty() {
        f.ok("define", json!({ "source": defs }));
    }
    f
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

    fn err(&self, tool: &str, input: Value) -> String {
        match self.call(tool, input) {
            Ok(v) => panic!("{tool}: expected an error, got {v}"),
            Err(ds) => ds[0].code.clone(),
        }
    }

    fn start(&self, expr: &str) -> u64 {
        let r = self.ok("debug_start", json!({ "expr": expr }));
        r["session"].as_u64().unwrap_or_else(|| panic!("{r}"))
    }

    fn step(&self, id: u64, mode: &str) -> Reply {
        self.call("debug_step", json!({ "session": id, "mode": mode }))
    }
}

const DEFS: &str = "(def g (fn (n) (* n 2)))
(def f (fn (x) (let ((y (+ x 1))) (+ 0 (g y)))))
(def small (fn (n) (< n 4)))
(law all_small (fn (n) (if (< n 0) true (small n))))";

#[test]
fn a_debug_session_over_mcp() {
    let f = fx(DEFS);
    let r = f.ok("debug_start", json!({ "expr": "(+ 0 (f 5))" }));
    let id = r["session"].as_u64().unwrap();
    assert_eq!(r["location"]["at"], "in expr: (+ 0 (f 5))", "{r}");
    assert_eq!(r["location"]["task"], 0);
    let b = f.ok("debug_break", json!({ "path": "g" }));
    assert_eq!(b, json!({ "id": 1, "path": "g" }));
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["location"]["at"], "in g: (* n 2)", "{r}");
    let fr = f.ok("debug_frames", json!({ "session": id }));
    assert_eq!(fr["tasks"][0]["current"], true, "{fr}");
    assert_eq!(fr["tasks"][0]["frames"][1]["frame"], 1, "{fr}");
    assert_eq!(
        fr["tasks"][0]["frames"][1]["locals"],
        json!([{"name": "x", "value": "5"}, {"name": "y", "value": "6"}]),
        "{fr}"
    );
    let v = f.ok(
        "debug_eval",
        json!({ "session": id, "frame": 1, "expr": "(g y)" }),
    );
    assert_eq!(v["value"], "12", "{v}");
    assert_eq!(v["type"], "Int", "{v}");
    assert_eq!(
        f.err(
            "debug_eval",
            json!({ "session": id, "frame": 0, "expr": "(println \"x\")" })
        ),
        "debug.eval_effect"
    );
    // A type error in the expression is the checker's own.
    assert!(
        f.err(
            "debug_eval",
            json!({ "session": id, "frame": 0, "expr": "(+ n true)" })
        )
        .starts_with("type.")
    );
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["value"], "12", "{r}");
    assert_eq!(r["ended"], true, "{r}");
    assert_eq!(f.step(id, "step").unwrap_err()[0].code, "debug.ended");
    assert_eq!(
        f.err("debug_frames", json!({ "session": id })),
        "debug.ended"
    );

    // Staleness.
    let id2 = f.start("(f 1)");
    f.ok("define", json!({ "source": "(def h 1)" }));
    assert_eq!(f.step(id2, "step").unwrap_err()[0].code, "debug.stale");
    // A stale session has ended.
    assert_eq!(f.step(id2, "step").unwrap_err()[0].code, "debug.ended");

    // Replay.
    let r = f.ok(
        "debug_start",
        json!({ "replay": { "property": "all_small" } }),
    );
    assert_eq!(
        r["location"]["at"], "in all_small: (if (< n 0) true (small n))",
        "{r}"
    );
    let id3 = r["session"].as_u64().unwrap();
    let fr = f.ok("debug_frames", json!({ "session": id3 }));
    assert_eq!(
        fr["tasks"][0]["frames"][0]["locals"],
        json!([{"name": "n", "value": "4"}]),
        "{fr}"
    );
    let v = f.ok(
        "debug_eval",
        json!({ "session": id3, "frame": 0, "expr": "(small n)" }),
    );
    assert_eq!(v["value"], "false", "{v}");
    assert_eq!(
        f.err("debug_start", json!({ "replay": { "property": "nope" } })),
        "store.not_found"
    );
    assert_eq!(
        f.err("debug_end", json!({ "session": 999 })),
        "debug.no_session"
    );
    assert_eq!(
        f.ok("debug_end", json!({ "session": id3 })),
        json!({ "ended": true })
    );
    let e = f.call("debug_end", json!({ "session": id3 })).unwrap_err();
    assert_eq!(e[0].code, "debug.ended");
    assert!(e[0].message.contains("`debug_end`"), "{}", e[0].message);
}

#[test]
fn at_most_four_sessions_stay_open() {
    let f = fx(DEFS);
    let ids: Vec<u64> = (0..5).map(|i| f.start(&format!("(f {i})"))).collect();
    // Starting the fifth ended the least recently used: the first. The error says why.
    let e = f.step(ids[0], "step").unwrap_err();
    assert_eq!(e[0].code, "debug.ended");
    assert!(e[0].message.contains("to make room"), "{}", e[0].message);
    for id in &ids[1..] {
        let r = f.step(*id, "step").unwrap();
        assert!(r["location"]["at"].is_string(), "{r}");
    }
    // Using a session keeps it: ids[1] was used before ids[2..], so a sixth ends ids[1]...
    // unless ids[1] is used again first. Use it, then start a sixth: ids[2] goes.
    f.step(ids[1], "step").unwrap();
    let sixth = f.start("(f 6)");
    assert_eq!(f.step(ids[2], "step").unwrap_err()[0].code, "debug.ended");
    for id in [ids[1], ids[3], ids[4], sixth] {
        assert!(f.step(id, "step").is_ok(), "session {id}");
    }
    // A session that ends frees its slot without ending another.
    assert_eq!(f.step(sixth, "continue").unwrap()["ended"], true);
    let seventh = f.start("(f 7)");
    for id in [ids[1], ids[3], ids[4], seventh] {
        assert!(f.step(id, "step").is_ok(), "session {id}");
    }
}

#[test]
fn assumptions_make_sessions_stale() {
    let f = fx("(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))");
    let id = f.start("(down 3)");
    f.ok("define", json!({ "source": "(assume-total down)" }));
    assert_eq!(f.step(id, "step").unwrap_err()[0].code, "debug.stale");
    let id = f.start("(down 3)");
    f.ok(
        "update",
        json!({ "name": "down", "source": "(assume-total down)" }),
    );
    assert_eq!(f.step(id, "step").unwrap_err()[0].code, "debug.stale");
    // Ending a stale session succeeds: it has ended.
    let id = f.start("(down 3)");
    f.ok("unassume", json!({ "name": "down" }));
    assert_eq!(
        f.ok("debug_end", json!({ "session": id })),
        json!({ "ended": true })
    );
    let e = f
        .call("debug_step", json!({ "session": id, "mode": "step" }))
        .unwrap_err();
    assert_eq!(e[0].code, "debug.ended");
    assert!(e[0].message.contains("`debug_end`"), "{}", e[0].message);
    f.ok("define", json!({ "source": "(assume-total down)" }));
    let id = f.start("(down 3)");
    f.ok("unassume", json!({ "name": "down" }));
    assert_eq!(
        f.err("debug_frames", json!({ "session": id })),
        "debug.stale"
    );
}

#[test]
fn other_mutations_make_sessions_stale() {
    let f = fx(DEFS);
    let stale_after = |tool: &str, input: Value| {
        let id = f.start("(f 1)");
        f.ok(tool, input);
        assert_eq!(
            f.err("debug_step", json!({ "session": id, "mode": "step" })),
            "debug.stale",
            "after {tool}"
        );
    };
    stale_after(
        "update",
        json!({ "name": "g", "source": "(def g (fn (n) (* n 3)))" }),
    );
    stale_after("rename", json!({ "old": "g", "new": "g2" }));
    f.ok(
        "define",
        json!({ "source": "(namespace geo)\n(def area 1)" }),
    );
    stale_after("rename_namespace", json!({ "old": "geo", "new": "shapes" }));
    stale_after("lib_remove", json!({ "mount": "lib.std", "force": true }));
    stale_after("lib_install", json!({ "bundle": "builtin" }));
    // Reading tools leave sessions alone.
    let id = f.start("(f 1)");
    f.ok("ls", json!({}));
    f.ok("eval", json!({ "expr": "(f 1)" }));
    f.ok("note_add", json!({ "name": "f", "text": "doubles" }));
    f.ok("check", json!({ "name": "all_small" }));
    assert!(f.step(id, "step").is_ok());
}

#[test]
fn a_replay_session_goes_stale() {
    let f = fx(DEFS);
    let r = f.ok(
        "debug_start",
        json!({ "replay": { "property": "all_small" } }),
    );
    let id = r["session"].as_u64().unwrap();
    f.ok(
        "update",
        json!({ "name": "small", "source": "(def small (fn (n) (< n 5)))" }),
    );
    assert_eq!(f.step(id, "continue").unwrap_err()[0].code, "debug.stale");
}

#[test]
fn limits_are_clamped() {
    let f = fx(DEFS);
    let r = f.ok(
        "debug_start",
        json!({ "expr": "(f 1)", "max_steps": u64::MAX, "timeout_ms": u64::MAX }),
    );
    assert_eq!(
        r["limits"],
        json!({ "max_steps": 1_000_000_000u64, "timeout_ms": 60_000 }),
        "{r}"
    );
    let id = r["session"].as_u64().unwrap();
    assert_eq!(f.step(id, "continue").unwrap()["value"], "4");
    // Defaults are eval's.
    let r = f.ok("debug_start", json!({ "expr": "(f 1)" }));
    assert_eq!(
        r["limits"],
        json!({ "max_steps": 1_000_000_000u64, "timeout_ms": 5000 }),
        "{r}"
    );
    // A small budget runs out like eval's.
    let r = f.ok("debug_start", json!({ "expr": "(f 1)", "max_steps": 0 }));
    assert_eq!(r["limits"]["max_steps"], 1, "{r}");
    let id = r["session"].as_u64().unwrap();
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["fault"]["code"], "eval.budget_exceeded", "{r}");
    assert_eq!(r["final"], true, "{r}");
}

#[test]
fn bad_parameters() {
    let f = fx(DEFS);
    let id = f.start("(f 1)");
    assert_eq!(
        f.err("debug_step", json!({ "session": id, "mode": "jump" })),
        "mcp.bad_params"
    );
    assert_eq!(
        f.err(
            "debug_eval",
            json!({ "session": id, "frame": 99, "expr": "1" })
        ),
        "mcp.bad_params"
    );
    assert_eq!(
        f.err(
            "debug_eval",
            json!({ "session": id, "frame": 0, "task": 7, "expr": "1" })
        ),
        "mcp.bad_params"
    );
    assert_eq!(
        f.err(
            "debug_eval",
            json!({ "session": id, "frame": -1, "expr": "1" })
        ),
        "mcp.bad_params"
    );
    // Exactly one of `expr` and `replay`.
    assert_eq!(f.err("debug_start", json!({})), "mcp.bad_params");
    assert_eq!(
        f.err(
            "debug_start",
            json!({ "expr": "1", "replay": { "property": "all_small" } })
        ),
        "mcp.bad_params"
    );
    assert_eq!(
        f.err("debug_break", json!({ "path": "nope" })),
        "store.not_found"
    );
    // The session is unharmed.
    assert!(f.step(id, "step").is_ok());
    // A breakpoint can be removed.
    let b = f.ok("debug_break", json!({ "path": "g" }));
    assert_eq!(
        f.ok("debug_unbreak", json!({ "id": b["id"] })),
        json!({ "removed": true })
    );
}

#[test]
fn output_and_faults_are_reported() {
    let f = fx("(def loud (fn (x) (let ((u (println \"hi\"))) (/ 10 x))))");
    let id = f.start("(loud 0)");
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["stdout"], "hi\n", "{r}");
    assert_eq!(r["fault"]["code"], "eval.div_by_zero", "{r}");
    assert_eq!(r["final"], true, "{r}");
    assert!(
        r["location"]["at"].as_str().unwrap().starts_with("in loud"),
        "{r}"
    );
    assert!(r["backtrace"].is_array(), "{r}");
    // A final fault leaves the frames to inspect.
    let fr = f.ok("debug_frames", json!({ "session": id }));
    assert_eq!(
        fr["tasks"][0]["frames"][0]["locals"][0]["name"], "x",
        "{fr}"
    );
    assert_eq!(f.step(id, "step").unwrap_err()[0].code, "debug.ended");
    // `finish` reports the returned value.
    let f = fx(DEFS);
    let id = f.start("(+ 0 (f 5))");
    f.ok("debug_break", json!({ "path": "g" }));
    f.step(id, "continue").unwrap();
    let r = f.step(id, "finish").unwrap();
    assert_eq!(r["returned"], "12", "{r}");
    assert!(
        r["location"]["at"].as_str().unwrap().starts_with("in f"),
        "{r}"
    );
}

#[test]
fn a_run_s_last_fault_ends_its_session() {
    let f =
        fx("(def bad (fn (u) (scope (fn (s) (let ((a (spawn (fn () (/ 1 0)) s))) (await a))))))");
    let id = f.start("(bad unit)");
    // The task's fault is a resumable stop.
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["fault"]["code"], "eval.div_by_zero", "{r}");
    assert_eq!(r["final"], false, "{r}");
    assert!(r.get("ended").is_none(), "{r}");
    // Continuing ends the run through the scope's close: nothing is left to inspect.
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["fault"]["code"], "eval.div_by_zero", "{r}");
    assert_eq!(r["final"], true, "{r}");
    assert_eq!(r["ended"], true, "{r}");
    assert_eq!(
        f.err("debug_frames", json!({ "session": id })),
        "debug.ended"
    );
}

#[test]
fn the_timeout_bounds_a_step_and_evals_get_fresh_limits() {
    let f = fx("(def spin (fn (n) (spin (+ n 1))))");
    let r = f.ok(
        "debug_start",
        json!({ "expr": "(spin 0)", "timeout_ms": 200, "max_steps": 1_000_000_000u64 }),
    );
    let id = r["session"].as_u64().unwrap();
    let t = std::time::Instant::now();
    let r = f.step(id, "continue").unwrap();
    assert!(
        t.elapsed() < std::time::Duration::from_secs(60),
        "{:?}",
        t.elapsed()
    );
    assert_eq!(r["fault"]["code"], "eval.timeout", "{r}");
    assert_eq!(r["final"], true, "{r}");
    let e = f.step(id, "step").unwrap_err();
    assert_eq!(e[0].code, "debug.ended");
    assert!(e[0].message.contains("final fault"), "{}", e[0].message);
    // The run is out of time, but an eval has its own.
    let v = f.ok(
        "debug_eval",
        json!({ "session": id, "frame": 0, "expr": "(+ n 1)" }),
    );
    assert!(v["value"].as_str().unwrap().parse::<u64>().is_ok(), "{v}");
}

#[test]
fn a_replay_shows_only_the_property_s_frame() {
    // The check harness applies the property in tail position and the replay holds until the
    // last argument is applied, so its frame is never on the stack while paused: debug_eval's
    // "check harness" refusal is a guard that no session reaches.
    let f = fx(DEFS);
    let r = f.ok(
        "debug_start",
        json!({ "replay": { "property": "all_small" } }),
    );
    let id = r["session"].as_u64().unwrap();
    let fr = f.ok("debug_frames", json!({ "session": id }));
    assert_eq!(
        fr["tasks"][0]["frames"].as_array().unwrap().len(),
        1,
        "{fr}"
    );
    assert_eq!(
        f.err(
            "debug_eval",
            json!({ "session": id, "frame": 1, "expr": "1" })
        ),
        "mcp.bad_params"
    );
}

#[test]
fn an_unknown_breakpoint_name_gets_suggestions() {
    let f = fx(DEFS);
    let e = f.call("debug_break", json!({ "path": "gg" })).unwrap_err();
    assert_eq!(e[0].code, "store.not_found");
    let d = f.call("view", json!({ "name": "gg" })).unwrap_err();
    assert_eq!(e[0].hint, d[0].hint);
}

#[test]
fn debug_start_takes_a_seed_but_no_real_clock() {
    let race = "(def two (fn (u) (scope (fn (s) (let ((a (spawn (fn () (print \"a\")) s))
                                                    (b (spawn (fn () (print \"b\")) s)))
                                                unit)))))";
    let f = fx(race);
    // The seed reaches the session: each seed's run prints what eval prints with it, and
    // these seeds print both orders.
    let mut seen = std::collections::BTreeSet::new();
    for seed in 0..8u64 {
        let want = f.ok("eval", json!({ "expr": "(two unit)", "seed": seed }))["stdout"].clone();
        seen.insert(want.to_string());
        let r = f.ok(
            "debug_start",
            json!({ "expr": "(two unit)", "seed": seed.to_string() }),
        );
        let id = r["session"].as_u64().unwrap_or_else(|| panic!("{r}"));
        let r = f.step(id, "continue").unwrap();
        assert_eq!(r["stdout"], want, "seed {seed}: {r}");
    }
    assert_eq!(seen.len(), 2, "{seen:?}");
    assert_eq!(
        f.err(
            "debug_start",
            json!({ "expr": "(two unit)", "clock": "real" })
        ),
        "mcp.bad_params"
    );
    assert_eq!(
        f.err("debug_start", json!({ "expr": "(two unit)", "seed": -3 })),
        "mcp.bad_params"
    );
    // `virtual` is allowed: it is the only clock.
    f.ok(
        "debug_start",
        json!({ "expr": "(two unit)", "clock": "virtual" }),
    );
}

// Debug sessions as pooled runs (C5 plan, A7), routed as the server routes them: their runs
// leave the worker. Timings are generous: other processes load the machine.

use std::time::{Duration, Instant};

use alang_interp::Halt;
use alang_mcp::Options;

/// A worker with `slots` eval slots; calls are routed (pooled work runs off the worker).
struct PoolFx {
    w: Worker,
    _dir: tempfile::TempDir,
}

fn pool_fx(slots: usize) -> PoolFx {
    let dir = tempfile::Builder::new()
        .prefix("alang-mcp-debug-pool-")
        .tempdir()
        .unwrap();
    let w = Worker::open_with(
        dir.path().join("code.db"),
        Options {
            eval_slots: Some(slots),
            ..Default::default()
        },
    )
    .unwrap();
    PoolFx { w, _dir: dir }
}

impl PoolFx {
    fn call(&self, tool: &str, input: Value) -> Reply {
        self.call_halt(tool, input, Halt::new())
    }

    fn call_halt(&self, tool: &str, input: Value, halt: Halt) -> Reply {
        let tool = tool.to_string();
        self.w
            .request_blocking(move |st| tools::route(st, &tool, input, halt))
    }

    /// `call_halt` on another thread; join the handle for its reply.
    fn spawn(&self, tool: &str, input: Value, halt: Halt) -> std::thread::JoinHandle<Reply> {
        let (w, tool) = (self.w.clone(), tool.to_string());
        std::thread::spawn(move || {
            w.request_blocking(move |st| tools::route(st, &tool, input, halt))
        })
    }

    fn code(&self, tool: &str, input: Value) -> String {
        match self.call(tool, input) {
            Ok(v) => panic!("{tool}: expected an error, got {v}"),
            Err(ds) => ds[0].code.clone(),
        }
    }

    /// A session spinning forever once continued, with limits no test reaches.
    fn spin_session(&self) -> Value {
        let r = self
            .call(
                "debug_start",
                json!({ "expr": "(spin 0)", "max_steps": 1_000_000_000u64, "timeout_ms": 60000 }),
            )
            .unwrap();
        r["session"].clone()
    }

    /// Waits (at most 30 s) until at least `n` runs hold an eval slot: a session thread that
    /// is actually running, not just a call that is in flight.
    fn until_running(&self, n: usize) {
        let deadline = Instant::now() + Duration::from_secs(30);
        loop {
            let running = self
                .w
                .call_blocking(|st| Ok(json!(st.pool.slots().running())))
                .unwrap();
            if running.as_u64().unwrap() as usize >= n {
                return;
            }
            assert!(Instant::now() < deadline, "only {running} running");
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    /// Waits (at most 30 s) until session `id` answers `debug.busy`.
    fn until_busy(&self, id: &Value) {
        let deadline = Instant::now() + Duration::from_secs(30);
        loop {
            match self.call("debug_frames", json!({ "session": id })) {
                Err(ds) if ds[0].code == "debug.busy" => return,
                r => assert!(Instant::now() < deadline, "never busy: {r:?}"),
            }
            std::thread::sleep(Duration::from_millis(10));
        }
    }
}

const SPIN: &str = "(def spin (fn (n) (spin (+ n 1))))\n(def g (fn (n) n))";

#[test]
fn a_paused_session_does_not_starve_evals() {
    let f = pool_fx(1);
    f.call("define", json!({ "source": SPIN })).unwrap();
    let r = f.call("debug_start", json!({ "expr": "(g 1)" })).unwrap();
    let id = r["session"].clone();
    assert!(id.is_u64(), "{r}");
    // The only slot is free while the session is paused.
    let r = f.call("eval", json!({ "expr": "(+ 1 1)" })).unwrap();
    assert_eq!(r["value"], "2");
    // And a step takes it back.
    let r = f
        .call("debug_step", json!({ "session": id, "mode": "continue" }))
        .unwrap();
    assert_eq!(r["value"], "1", "{r}");
}

#[test]
fn a_running_step_leaves_the_worker_free_and_the_session_busy() {
    let f = pool_fx(2);
    f.call("define", json!({ "source": SPIN })).unwrap();
    let id = f.spin_session();
    let step = f.spawn(
        "debug_step",
        json!({ "session": id, "mode": "continue" }),
        Halt::new(),
    );
    f.until_busy(&id);
    f.until_running(1);
    let t = Instant::now();
    f.call("ls", json!({})).unwrap();
    assert!(t.elapsed() < Duration::from_secs(10), "{:?}", t.elapsed());
    // Breakpoints are the server's: setting one does not wait on the session.
    assert_eq!(
        f.call("debug_break", json!({ "path": "g" })).unwrap()["id"],
        1
    );
    for (tool, input) in [
        ("debug_frames", json!({ "session": id })),
        ("debug_step", json!({ "session": id, "mode": "step" })),
        (
            "debug_eval",
            json!({ "session": id, "frame": 0, "expr": "1" }),
        ),
    ] {
        assert_eq!(f.code(tool, input), "debug.busy", "{tool}");
    }
    // debug_end on a busy session interrupts it; the step's reply then says it ended.
    let t = Instant::now();
    assert_eq!(
        f.call("debug_end", json!({ "session": id })).unwrap()["ended"],
        true
    );
    assert!(t.elapsed() < Duration::from_secs(10), "{:?}", t.elapsed());
    let r = step.join().unwrap().unwrap();
    assert_eq!(r["ended"], true, "{r}");
    assert_eq!(
        f.code("debug_step", json!({ "session": id, "mode": "step" })),
        "debug.ended"
    );
}

#[test]
fn a_cancelled_step_pauses_the_session() {
    let f = pool_fx(2);
    f.call("define", json!({ "source": SPIN })).unwrap();
    let id = f.spin_session();
    let h = Halt::new();
    let step = f.spawn(
        "debug_step",
        json!({ "session": id, "mode": "continue" }),
        h.clone(),
    );
    f.until_busy(&id);
    f.until_running(1);
    h.request();
    let r = step.join().unwrap().unwrap();
    assert_eq!(r["interrupted"], true, "{r}");
    assert!(
        r["location"]["at"].as_str().unwrap().starts_with("in spin"),
        "{r}"
    );
    assert!(r.get("ended").is_none(), "{r}");
    // The session is usable: not busy, and it steps.
    f.call("debug_frames", json!({ "session": id })).unwrap();
    let r = f
        .call("debug_step", json!({ "session": id, "mode": "step" }))
        .unwrap();
    assert!(r.get("interrupted").is_none(), "{r}");
    assert!(r["location"].is_object(), "{r}");
}

#[test]
fn a_cancelled_debug_eval_leaves_the_session_paused() {
    let f = pool_fx(2);
    f.call("define", json!({ "source": SPIN })).unwrap();
    let r = f
        .call(
            "debug_start",
            json!({ "expr": "(g 1)", "max_steps": 1_000_000_000u64, "timeout_ms": 60000 }),
        )
        .unwrap();
    let id = r["session"].clone();
    let h = Halt::new();
    let eval = f.spawn(
        "debug_eval",
        json!({ "session": id, "frame": 0, "expr": "(spin 0)" }),
        h.clone(),
    );
    f.until_busy(&id);
    f.until_running(1);
    h.request();
    assert_eq!(eval.join().unwrap().unwrap_err()[0].code, "eval.cancelled");
    let r = f
        .call("debug_step", json!({ "session": id, "mode": "continue" }))
        .unwrap();
    assert_eq!(r["value"], "1", "{r}");
}

#[test]
fn evicting_a_busy_session_does_not_block() {
    use alang_mcp::debug::MAX_SESSIONS;
    let f = pool_fx(MAX_SESSIONS + 1);
    f.call("define", json!({ "source": SPIN })).unwrap();
    let (mut ids, mut steps) = (Vec::new(), Vec::new());
    for _ in 0..MAX_SESSIONS {
        let id = f.spin_session();
        steps.push(f.spawn(
            "debug_step",
            json!({ "session": id, "mode": "continue" }),
            Halt::new(),
        ));
        f.until_busy(&id);
        f.until_running(ids.len() + 1);
        ids.push(id);
    }
    let t = Instant::now();
    let r = f.call("debug_start", json!({ "expr": "(g 1)" })).unwrap();
    assert!(r["session"].is_u64(), "{r}");
    assert!(t.elapsed() < Duration::from_secs(10), "{:?}", t.elapsed());
    // The first (least recently used) session was ended; its step reply says so.
    let first = steps.remove(0).join().unwrap().unwrap();
    assert_eq!(first["ended"], true, "{first}");
    assert_eq!(
        f.code("debug_frames", json!({ "session": ids[0] })),
        "debug.ended"
    );
    // End the rest, so the test doesn't wait for their budgets.
    for id in &ids[1..] {
        f.call("debug_end", json!({ "session": id })).unwrap();
    }
    for s in steps {
        assert_eq!(s.join().unwrap().unwrap()["ended"], true);
    }
}

#[test]
fn ending_a_session_halts_its_running_debug_eval() {
    let f = pool_fx(2);
    f.call("define", json!({ "source": SPIN })).unwrap();
    let r = f
        .call(
            "debug_start",
            json!({ "expr": "(g 1)", "max_steps": 1_000_000_000u64, "timeout_ms": 60000 }),
        )
        .unwrap();
    let id = r["session"].clone();
    let t = Instant::now();
    let eval = f.spawn(
        "debug_eval",
        json!({ "session": id, "frame": 0, "expr": "(spin 0)" }),
        Halt::new(),
    );
    f.until_busy(&id);
    f.until_running(1);
    assert_eq!(
        f.call("debug_end", json!({ "session": id })).unwrap()["ended"],
        true
    );
    // Halted, not run to its 60 s budget.
    assert_eq!(eval.join().unwrap().unwrap_err()[0].code, "eval.cancelled");
    assert!(t.elapsed() < Duration::from_secs(40), "{:?}", t.elapsed());
    assert_eq!(
        f.code("debug_frames", json!({ "session": id })),
        "debug.ended"
    );
}

#[test]
fn a_cancelled_debug_start_ends_its_session() {
    // A cancelled request's reply is dropped, so its client never learns the session's id: the
    // session must not stay open, holding one of the four places.
    let f = pool_fx(2);
    f.call("define", json!({ "source": SPIN })).unwrap();
    let h = Halt::new();
    h.request();
    let r = f
        .call_halt("debug_start", json!({ "expr": "(g 1)" }), h)
        .unwrap();
    assert_eq!(r["ended"], true, "{r}");
    let id = r["session"].clone();
    let err = f
        .call("debug_frames", json!({ "session": id }))
        .unwrap_err();
    assert_eq!(err[0].code, "debug.ended", "{err:?}");
    assert!(err[0].message.contains("cancelled"), "{}", err[0].message);
    // An uncancelled start keeps its session.
    let r = f.call("debug_start", json!({ "expr": "(g 1)" })).unwrap();
    assert!(r.get("ended").is_none(), "{r}");
    f.call("debug_frames", json!({ "session": r["session"] }))
        .unwrap();
}

/// The bug report (repro/debug-eval-polymorphic): paused in `id`, `x` holds 3, so it is typed
/// as an `Int` (D1.5), and the reply says which variable was read.
#[test]
fn debug_eval_types_a_polymorphic_local_at_its_value() {
    let f = fx("(def id (fn (x) x))");
    let id = f.start("(id 3)");
    f.ok("debug_break", json!({ "path": "id" }));
    f.step(id, "continue").unwrap();
    let v = f.ok(
        "debug_eval",
        json!({ "session": id, "frame": 0, "expr": "x" }),
    );
    assert_eq!(
        v,
        json!({ "value": "3", "type": "Int", "effects": [], "instance": { "a": "Int" } })
    );
    let v = f.ok(
        "debug_eval",
        json!({ "session": id, "frame": 0, "expr": "(+ x 1)" }),
    );
    assert_eq!(v["value"], "4");
    // A monomorphic frame's reply is as before.
    let f = fx("(def g (fn (n) (* n 2)))");
    let id = f.start("(g 1)");
    f.ok("debug_break", json!({ "path": "g" }));
    f.step(id, "continue").unwrap();
    let v = f.ok(
        "debug_eval",
        json!({ "session": id, "frame": 0, "expr": "n" }),
    );
    assert_eq!(v, json!({ "value": "1", "type": "Int", "effects": [] }));
}

/// A frame where refining `a` to Int clashes with the definition: an expression binding `r`'s
/// element type to Int conflicts with the later `(C x …)` at the rigid `a`.
const ACC: &str = "(data (L a) (N) (C a (L a)))\n(def kk2 (fn (z) (Pair z 0)))\n(def acc (fn (x) (let ((r (ref (N)))) (let ((u (kk2 r))) (let ((v (ref-set! (C x (N)) r))) (ref-get r))))))";

/// An expression the instance would make conflict with the definition is typed for every
/// instance instead, as before D1.5 (no `instance` in the reply), and a note says so.
#[test]
fn debug_eval_falls_back_to_every_instance() {
    let f = fx(ACC);
    let id = f.start("(acc 3)");
    f.ok("debug_break", json!({ "path": "kk2" }));
    f.step(id, "continue").unwrap();
    let mut v = f.ok(
        "debug_eval",
        json!({ "session": id, "frame": 1, "expr": "(C x (ref-get r))" }),
    );
    let notes = v["notes"].clone();
    assert_eq!(notes.as_array().map(Vec::len), Some(1), "{v}");
    assert_eq!(notes[0]["code"], "debug.every_instance", "{v}");
    assert_eq!(
        notes[0]["message"],
        "typed for every instance: at the paused instance, the expression conflicts with how \
         `acc` uses its locals",
        "{v}"
    );
    v.as_object_mut().unwrap().remove("notes");
    assert_eq!(
        v,
        json!({ "value": "(C 3 (N))", "type": "(L a)", "effects": ["st", "div"] })
    );
}

/// When the expression fails both at the paused instance and for every instance, the error
/// typed for every instance says why it was typed so, and no hint calls a variable the
/// instance shows rigid.
#[test]
fn an_error_typed_for_every_instance_says_why() {
    let f = fx(ACC);
    let id = f.start("(acc 3)");
    f.ok("debug_break", json!({ "path": "kk2" }));
    f.step(id, "continue").unwrap();
    let why = "at the paused instance this expression conflicts with how `acc` uses its locals, \
               so it is typed for every instance";
    for expr in ["(C (+ x 1) (ref-get r))", "(C 1 (ref-get r))"] {
        let ds = f
            .call(
                "debug_eval",
                json!({ "session": id, "frame": 1, "expr": expr }),
            )
            .unwrap_err();
        assert_eq!(ds[0].code, "type.mismatch", "{expr}: {ds:#?}");
        let hint = ds[0].hint.as_deref().unwrap_or_default();
        assert!(hint.starts_with(why), "{expr}: {hint}");
        assert!(!hint.contains("type variable"), "{expr}: {hint}");
        assert!(!hint.contains("polymorphic"), "{expr}: {hint}");
    }
    // The conflict keeps its own hint after it.
    let ds = f
        .call(
            "debug_eval",
            json!({ "session": id, "frame": 1, "expr": "(C 1 (ref-get r))" }),
        )
        .unwrap_err();
    let hint = ds[0].hint.as_deref().unwrap_or_default();
    assert!(
        hint.contains("conflicts with how this frame's definition uses its locals"),
        "{hint}"
    );
}

/// A type variable no local's value shows stays rigid; refusing an expression over it names
/// the local and why its value doesn't show the type (D1.5).
#[test]
fn a_variable_no_value_shows_says_which_local_and_why() {
    // (Not `(fn (f x) (f x))`: that is std's `ident` by hash, and its frame names its binders.)
    let f = fx("(def ap (fn (x f) (f x)))");
    let id = f.start("(ap 3 (fn (k) (+ k 1)))");
    f.ok("debug_break", json!({ "path": "ap" }));
    f.step(id, "continue").unwrap();
    // `x` holds 3, so `a` is Int; `f` is a function, so its result type `b` stays rigid.
    let ds = f
        .call(
            "debug_eval",
            json!({ "session": id, "frame": 0, "expr": "(+ (f x) 1)" }),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "type.mismatch", "{ds:#?}");
    let hint = ds[0].hint.as_deref().unwrap_or_default();
    for part in ["`f`", "`ap`", "`b`", "is a function", "debug_frames"] {
        assert!(hint.contains(part), "{part} not in {hint}");
    }

    // An empty list.
    let f = fx(
        "(data (L a) (N) (C a (L a)))\n(def len (fn (xs) (match xs ((N) 0) ((C _ t) (+ 1 (len t))))))",
    );
    let id = f.start("(len (N))");
    f.ok("debug_break", json!({ "path": "len" }));
    f.step(id, "continue").unwrap();
    let ds = f
        .call(
            "debug_eval",
            json!({ "session": id, "frame": 0, "expr": "(match xs ((C y _) (+ y 1)) ((N) 0))" }),
        )
        .unwrap_err();
    let hint = ds[0].hint.as_deref().unwrap_or_default();
    assert!(
        hint.contains("`xs` holds `(N)`, which doesn't show what `a` is"),
        "{hint}"
    );

    // A mismatch that involves no type variable gets no such hint.
    let ds = f
        .call(
            "debug_eval",
            json!({ "session": id, "frame": 0, "expr": "(+ 1 true)" }),
        )
        .unwrap_err();
    assert!(
        !ds[0]
            .hint
            .as_deref()
            .unwrap_or_default()
            .contains("polymorphic"),
        "{ds:#?}"
    );
    // Nor does one whose unification variable merely prints as `a`.
    let ds = f
        .call(
            "debug_eval",
            json!({ "session": id, "frame": 0, "expr": "(+ 1 (fn (y) y))" }),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "type.mismatch", "{ds:#?}");
    assert!(
        !ds[0]
            .hint
            .as_deref()
            .unwrap_or_default()
            .contains("polymorphic"),
        "{ds:#?}"
    );

    // Several locals of the variable's type, none of whose values shows it.
    let f = fx(
        "(data (L a) (N) (C a (L a)))\n(def pick (fn (xs ys) (match xs ((N) ys) ((C _ _) xs))))",
    );
    let id = f.start("(pick (N) (N))");
    f.ok("debug_break", json!({ "path": "pick" }));
    f.step(id, "continue").unwrap();
    let ds = f
        .call(
            "debug_eval",
            json!({ "session": id, "frame": 0, "expr": "(match xs ((C y _) (+ y 1)) ((N) 0))" }),
        )
        .unwrap_err();
    let hint = ds[0].hint.as_deref().unwrap_or_default();
    assert!(
        hint.starts_with(
            "`xs`, `ys` are polymorphic in `pick` (`a`); `xs` holds `(N)`, which doesn't show \
             what `a` is; `ys` holds `(N)`, which doesn't show what `a` is; read values with"
        ),
        "{hint}"
    );
}

/// A `debug_eval` value is bounded (review R4): the interpreter's debugger cuts a printed value
/// at 10000 bytes (`debug/evaluate.rs`), well inside the 1 MiB an `eval` value may take.
#[test]
fn debug_eval_bounds_the_printed_value() {
    let f = fx("(data (L a) (N) (C a (L a)))
(def build (fn (n acc) (if (eq n 0) acc (build (- n 1) (C n acc)))))
(def g (fn (n) (* n 2)))");
    let id = f.start("(g 1)");
    let v = f.ok(
        "debug_eval",
        json!({ "session": id, "frame": 0, "expr": "(build 200000 (N))" }),
    );
    let v = v["value"].as_str().unwrap();
    assert!(v.starts_with("(C 1 (C 2 "), "{}", &v[..40]);
    assert!(v.len() <= 10_100, "{} bytes", v.len());
    assert!(v.len() < tools::MAX_VALUE);
    let small = f.ok(
        "debug_eval",
        json!({ "session": id, "frame": 0, "expr": "(+ 1 2)" }),
    );
    assert_eq!(small["value"], "3");
}

// D2a: server-wide breakpoints at any path, with conditions (B1–B5, B9).

#[test]
fn breakpoints_are_set_before_a_session_and_listed() {
    let f = fx(DEFS);
    let b = f.ok(
        "debug_break",
        json!({ "path": "f/body/fn-body/let-body/arg[1]" }),
    );
    assert_eq!(
        b,
        json!({ "id": 1, "path": "f/body/fn-body/let-body/arg[1]" })
    );
    let id = f.start("(+ 0 (f 5))");
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["location"]["at"], "in f: (g y)", "{r}");
    assert_eq!(r["breakpoint"], json!({ "id": 1 }), "{r}");
    let l = f.ok("debug_breaks", json!({}));
    assert_eq!(
        l,
        json!({ "breakpoints": [{ "id": 1, "path": "f/body/fn-body/let-body/arg[1]" }] })
    );
    assert_eq!(
        f.ok("debug_unbreak", json!({ "id": 1 })),
        json!({ "removed": true })
    );
    assert_eq!(
        f.err("debug_unbreak", json!({ "id": 1 })),
        "debug.no_breakpoint"
    );
    assert_eq!(
        f.ok("debug_breaks", json!({})),
        json!({ "breakpoints": [] })
    );
    // Removed while paused: the next step no longer stops there.
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["value"], "12", "{r}");
}

#[test]
fn a_breakpoint_set_while_paused_applies_to_the_next_step() {
    let f = fx(DEFS);
    let id = f.start("(+ (g 1) (f 5))");
    let b = f.ok("debug_break", json!({ "path": "g" }));
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["location"]["at"], "in g: (* n 2)", "{r}");
    assert_eq!(r["breakpoint"]["id"], b["id"], "{r}");
    // Another, in f; and g's removed: the next stop is f's.
    f.ok("debug_break", json!({ "path": "f/body/fn-body/bind[0]" }));
    f.ok("debug_unbreak", json!({ "id": 1 }));
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["location"]["at"], "in f: (+ x 1)", "{r}");
    assert_eq!(r["breakpoint"], json!({ "id": 2 }), "{r}");
    // A second session gets the server's breakpoints too.
    let id2 = f.start("(f 1)");
    let r = f.step(id2, "continue").unwrap();
    assert_eq!(r["breakpoint"], json!({ "id": 2 }), "{r}");
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["value"], "14", "{r}");
}

/// A `letrec`'s members are locals (LR1 FU-1): listed, callable and usable in a condition.
#[test]
fn letrec_members_are_locals_over_mcp() {
    let f = fx(
        "(def ev? (fn (n) (letrec ((ev (fn (k) (if (eq k 0) true (od (- k 1))))) \
                (od (fn (k) (if (eq k 0) false (ev (- k 1)))))) (ev n))))",
    );
    // ev 3 -> od 2 -> ev 1 -> od 0: od stops where `(ev k)` holds, at 2 and at 0.
    f.ok(
        "debug_break",
        json!({ "path": "ev?/body/fn-body/bind[1]/fn-body", "when": "(ev k)" }),
    );
    let id = f.start("(ev? 3)");
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["breakpoint"], json!({ "id": 1 }), "{r}");
    let fr = f.ok("debug_frames", json!({ "session": id }));
    assert_eq!(
        fr["tasks"][0]["frames"][0]["locals"],
        // od uses no outer variable, so `n` is not captured.
        json!([
            {"name": "ev", "value": "<function>"},
            {"name": "od", "value": "<function>"},
            {"name": "k", "value": "2"}
        ]),
        "{fr}"
    );
    let v = f.ok(
        "debug_eval",
        json!({ "session": id, "frame": 0, "expr": "(od 3)" }),
    );
    assert_eq!(v["value"], "true", "{v}");
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["breakpoint"], json!({ "id": 1 }), "{r}");
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["value"], "false", "{r}");
}

/// `x : a` in `id`: `(> x 5)` needs the paused instance, so it is typed at each hit (D1.5).
#[test]
fn a_conditional_breakpoint_over_mcp_typed_per_hit() {
    let f = fx("(def id (fn (x) x))\n(def run (fn (k) (+ (id k) (id (+ k 10)))))");
    let b = f.ok("debug_break", json!({ "path": "id", "when": "(> x 5)" }));
    assert_eq!(
        b,
        json!({ "id": 1, "path": "id", "when": "(> x 5)", "typing": "per_hit" })
    );
    let id = f.start("(run 1)");
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["breakpoint"], json!({ "id": 1 }), "{r}");
    let v = f.ok(
        "debug_eval",
        json!({ "session": id, "frame": 0, "expr": "x" }),
    );
    assert_eq!(v["value"], "11");
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["value"], "12", "{r}");
    // Typed once for every instance where the frame's types are concrete.
    f.ok("debug_unbreak", json!({ "id": 1 }));
    let b = f.ok(
        "debug_break",
        json!({ "path": "run/body/fn-body/arg[0]", "when": "(eq k 2)" }),
    );
    assert_eq!(b["typing"], "once", "{b}");
    let id = f.start("(+ (run 1) (run 2))");
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["breakpoint"], json!({ "id": 2 }), "{r}");
    let v = f.ok(
        "debug_eval",
        json!({ "session": id, "frame": 0, "expr": "k" }),
    );
    assert_eq!(v["value"], "2");
}

#[test]
fn a_condition_that_faults_stops_with_its_errors() {
    let f = fx("(def g (fn (n) (* n 2)))");
    f.ok(
        "debug_break",
        json!({ "path": "g", "when": "(< (/ 10 n) 3)" }),
    );
    let id = f.start("(+ (g 5) (g 0))");
    // n = 5: (/ 10 5) is 2, so it stops.
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["breakpoint"], json!({ "id": 1 }), "{r}");
    // n = 0: the condition faults, and the stop says so.
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["breakpoint"]["id"], 1, "{r}");
    let code = r["breakpoint"]["errors"][0]["code"].as_str().unwrap();
    assert_eq!(code, "eval.div_by_zero", "{r}");
    assert_eq!(r["location"]["at"], "in g: (* n 2)", "{r}");
}

#[test]
fn a_bad_condition_is_refused_at_set_time() {
    let f = fx("(def g (fn (n) (* n 2)))");
    let code = f.err("debug_break", json!({ "path": "g", "when": "(+ n true)" }));
    assert!(code.starts_with("type."), "{code}");
    assert_eq!(
        f.err("debug_break", json!({ "path": "g", "when": "n" })),
        "debug.condition_type"
    );
    let e = f
        .call("debug_break", json!({ "path": "g/body/nope" }))
        .unwrap_err();
    assert_eq!(e[0].code, "debug.no_path", "{e:?}");
    assert!(
        e[0].hint.as_deref().unwrap().contains("g/body/fn-body"),
        "{e:?}"
    );
    // The old shape, with a hint naming both.
    for old in [
        json!({ "session": 1, "name": "g" }),
        json!({ "session": 1, "name": "g", "enable": false }),
        json!({ "path": "g", "enable": false }),
    ] {
        let e = f.call("debug_break", old).unwrap_err();
        assert_eq!(e[0].code, "mcp.bad_params", "{e:?}");
        let hint = e[0].hint.as_deref().unwrap();
        assert!(
            hint.contains("`path`") && hint.contains("`debug_unbreak"),
            "{hint}"
        );
        assert!(e[0].message.contains("{session, name, enable}"), "{e:?}");
    }
    // None of them was set.
    assert_eq!(
        f.ok("debug_breaks", json!({})),
        json!({ "breakpoints": [] })
    );
}

#[test]
fn breakpoints_follow_renames_and_updates() {
    let f = fx("(def g (fn (n) (* n 2)))");
    f.ok("debug_break", json!({ "path": "g/body/fn-body/arg[0]" }));
    f.ok("debug_break", json!({ "path": "g", "when": "(> n 1)" }));
    f.ok("rename", json!({ "old": "g", "new": "h" }));
    let l = f.ok("debug_breaks", json!({}));
    assert_eq!(
        l,
        json!({ "breakpoints": [
            { "id": 1, "path": "h/body/fn-body/arg[0]" },
            { "id": 2, "path": "h", "when": "(> n 1)", "typing": "once" },
        ] })
    );
    // An update whose body still has the path: the breakpoints move to it.
    f.ok(
        "update",
        json!({ "name": "h", "source": "(def h (fn (n) (+ n 1)))" }),
    );
    let l = f.ok("debug_breaks", json!({}));
    assert!(l["breakpoints"][0].get("orphaned").is_none(), "{l}");
    let id = f.start("(h 4)");
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["breakpoint"], json!({ "id": 2 }), "{r}");
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["breakpoint"], json!({ "id": 1 }), "{r}");
    assert_eq!(r["location"]["at"], "in h: n", "{r}");
    assert_eq!(f.step(id, "continue").unwrap()["value"], "5");
    // One without it: orphaned, listed, never hit. The entry breakpoint moves; `n` has a
    // type variable's type there, so its `when` is typed per hit.
    f.ok(
        "update",
        json!({ "name": "h", "source": "(def h (fn (n) n))" }),
    );
    let l = f.ok("debug_breaks", json!({}));
    let why = l["breakpoints"][0]["orphaned"].as_str().unwrap();
    assert!(why.contains("h/body/fn-body/arg[0]"), "{l}");
    assert!(l["breakpoints"][1].get("orphaned").is_none(), "{l}");
    assert_eq!(l["breakpoints"][1]["typing"], "per_hit", "{l}");
    f.ok("debug_unbreak", json!({ "id": 2 }));
    let id = f.start("(h 4)");
    assert_eq!(f.step(id, "continue").unwrap()["value"], "4");
    f.ok("debug_unbreak", json!({ "id": 1 }));
    assert_eq!(
        f.ok("debug_breaks", json!({})),
        json!({ "breakpoints": [] })
    );
}

/// Through `route`, as the server runs it: the pooled step has its condition typed on the
/// worker (`State::back`), and a conditional breakpoint stops in a step the worker never waits
/// on.
#[test]
fn a_pooled_step_types_its_condition_on_the_worker() {
    let f = pool_fx(2);
    f.call(
        "define",
        json!({ "source": "(def id (fn (x) x))\n(def run (fn (k) (+ (id k) (id (+ k 10)))))" }),
    )
    .unwrap();
    f.call("debug_break", json!({ "path": "id", "when": "(> x 5)" }))
        .unwrap();
    let r = f.call("debug_start", json!({ "expr": "(run 1)" })).unwrap();
    let id = r["session"].clone();
    let r = f
        .call("debug_step", json!({ "session": id, "mode": "continue" }))
        .unwrap();
    assert_eq!(r["breakpoint"], json!({ "id": 1 }), "{r}");
    let v = f
        .call(
            "debug_eval",
            json!({ "session": id, "frame": 0, "expr": "x" }),
        )
        .unwrap();
    assert_eq!(v["value"], "11");
}

/// The bound on every wait in the typer tests: they fail rather than hang.
const WAIT: Duration = Duration::from_secs(180);

/// `h`'s value, or a panic if it takes longer than [`WAIT`].
fn join_within<T>(what: &str, h: std::thread::JoinHandle<T>) -> T {
    let deadline = Instant::now() + WAIT;
    while !h.is_finished() {
        assert!(Instant::now() < deadline, "{what} never finished");
        std::thread::sleep(Duration::from_millis(10));
    }
    h.join().unwrap()
}

/// A pooled step waiting on the worker to type its breakpoint's condition (B5), and what the
/// test needs to finish it.
struct Typing {
    /// The test's worker job, which holds the worker until `release`.
    job: std::thread::JoinHandle<Reply>,
    /// The step's reply.
    done: std::sync::mpsc::Receiver<Reply>,
    /// Runs each closure in the job, on the worker; `None` releases it.
    on_worker: std::sync::mpsc::Sender<Option<OnWorker>>,
    /// The eval that held the only slot. Its cancelled reply is made on the worker (it locates
    /// the halt), so it is joined only after `release`.
    holder: std::thread::JoinHandle<Reply>,
    session: Value,
}

/// Work for the test's worker job.
type OnWorker = Box<dyn FnOnce(&mut alang_mcp::State) + Send>;

impl Typing {
    /// `tool` routed on the worker by the test's job, which still holds it: before anything
    /// queued behind the job (the step's typing). Only for a tool answered on the worker.
    fn route_now(&self, tool: &'static str, input: Value) -> Reply {
        use alang_mcp::worker::Answer;
        let (tx, rx) = std::sync::mpsc::channel();
        self.on_worker
            .send(Some(Box::new(move |st| {
                let r = match tools::route(st, tool, input, Halt::new()) {
                    Answer::Now(r) => r,
                    Answer::Later(_) => panic!("{tool} is answered on the worker"),
                };
                let _ = tx.send(r);
            })))
            .unwrap();
        rx.recv_timeout(WAIT).expect("the job never ran it")
    }

    /// Releases the worker; the step's reply.
    fn finish(self) -> Value {
        self.on_worker.send(None).unwrap();
        let r = self
            .done
            .recv_timeout(WAIT)
            .expect("the step never replied");
        join_within("the worker job", self.job).unwrap();
        assert_eq!(
            join_within("the holding eval", self.holder).unwrap_err()[0].code,
            "eval.cancelled"
        );
        r.unwrap()
    }
}

/// A pooled `continue` waiting on the worker to type its breakpoint's condition (B5), with the
/// worker held by a job of the test's: the `debug_step` is routed in that job, and its pooled
/// work run on a thread of the test's. The only eval slot is first held by a sleeping eval, so
/// the step is seen to queue for it, get it and give it back: it is then typing.
fn step_waiting_on_the_typer(f: &PoolFx, halt: Halt) -> Typing {
    use alang_mcp::worker::{Answer, Done};
    use std::sync::mpsc::channel;
    f.call(
        "define",
        json!({ "source": "(def id (fn (x) x))\n(def run (fn (k) (+ (id k) (id (+ k 10)))))" }),
    )
    .unwrap();
    f.call("debug_break", json!({ "path": "id", "when": "(> x 5)" }))
        .unwrap();
    let r = f.call("debug_start", json!({ "expr": "(run 1)" })).unwrap();
    let session = r["session"].clone();
    let (stx, srx) = channel();
    f.w.call_blocking(move |st| {
        stx.send(st.pool.slots().clone()).unwrap();
        Ok(Value::Null)
    })
    .unwrap();
    let slots: alang_interp::Slots = srx.recv_timeout(WAIT).unwrap();
    // Holds the only slot until halted.
    let hold = Halt::new();
    let holder = f.spawn(
        "eval",
        json!({ "expr": "(let ((u (sleep 60000))) 1)", "clock": "real", "timeout_ms": 120000 }),
        hold.clone(),
    );
    f.until_running(1);
    let (done_tx, done) = channel();
    let (on_worker, jobs) = channel::<Option<OnWorker>>();
    let (w, input) = (
        f.w.clone(),
        json!({ "session": session, "mode": "continue" }),
    );
    let job = std::thread::spawn(move || {
        w.request_blocking(move |st| {
            match tools::route(st, "debug_step", input, halt) {
                Answer::Now(r) => {
                    let _ = done_tx.send(r);
                }
                Answer::Later(work) => {
                    std::thread::spawn(move || {
                        let r = match work() {
                            Done::Reply(r) => r,
                            Done::OnWorker(_) => panic!("a step's reply is made off the worker"),
                        };
                        let _ = done_tx.send(r);
                    });
                }
            }
            // The worker serves nothing else (the step's typing) until released, or the test
            // gave up (`on_worker` dropped).
            while let Ok(Some(job)) = jobs.recv_timeout(WAIT) {
                job(st);
            }
            Answer::Now(Ok(Value::Null))
        })
    });
    let until = |what: &str, ok: &dyn Fn() -> bool| {
        let deadline = Instant::now() + WAIT;
        while !ok() {
            assert!(Instant::now() < deadline, "never {what}");
            std::thread::sleep(Duration::from_millis(5));
        }
    };
    until("queued", &|| slots.queued() == 1);
    hold.request();
    // The step got the slot and gave it back: it waits on the typer.
    until("typing", &|| slots.queued() == 0 && slots.running() == 0);
    Typing {
        job,
        done,
        on_worker,
        holder,
        session,
    }
}

/// Cancelling a pooled step while its condition is being typed: the cancel takes effect once
/// the worker has typed it (after the worker's current job), as an interrupt, not a condition
/// error; the session is then free, and the next step is not interrupted.
#[test]
fn a_step_cancelled_while_its_condition_is_typed_is_interrupted() {
    let f = pool_fx(1);
    let h = Halt::new();
    let t = step_waiting_on_the_typer(&f, h.clone());
    let id = t.session.clone();
    h.request();
    let r = t.finish();
    assert_eq!(r["interrupted"], true, "{r}");
    assert!(
        r.get("breakpoint")
            .is_none_or(|b| b.get("errors").is_none()),
        "{r}"
    );
    // The condition was not run: the step paused at the first hit, `x = 1`, where `(> x 5)`
    // is false and a run condition would have passed it.
    assert_eq!(r["location"]["at"], "in id: x", "{r}");
    let v = f
        .call(
            "debug_eval",
            json!({ "session": id, "frame": 0, "expr": "x" }),
        )
        .unwrap();
    assert_eq!(v["value"], "1", "{v}");
    let r = f
        .call("debug_step", json!({ "session": id, "mode": "continue" }))
        .unwrap();
    assert_eq!(r["breakpoint"], json!({ "id": 1 }), "{r}");
    assert!(r.get("interrupted").is_none(), "{r}");
}

/// `debug_end` while a pooled step's condition is being typed: the step's reply says the
/// session ended, and it has.
#[test]
fn ending_a_session_while_its_condition_is_typed() {
    let f = pool_fx(1);
    let t = step_waiting_on_the_typer(&f, Halt::new());
    let id = t.session.clone();
    let end = t.route_now("debug_end", json!({ "session": id })).unwrap();
    assert_eq!(end["ended"], true);
    let r = t.finish();
    assert_eq!(r["ended"], true, "{r}");
    assert_eq!(
        f.code("debug_frames", json!({ "session": id })),
        "debug.ended"
    );
}

// D2a: watches (B6, B7).

const BUMP: &str = "(def bump (fn (r) (ref-set! (+ (ref-get r) 1) r)))\n\
                    (def run (fn (k) (let ((r (ref k)) (u (bump r)) (v (bump r))) (ref-get r))))";

#[test]
fn a_watch_over_mcp() {
    let f = fx(BUMP);
    f.ok("debug_break", json!({ "path": "bump" }));
    let id = f.start("(run 1)");
    f.step(id, "continue").unwrap();
    let w = f.ok(
        "debug_watch",
        json!({ "session": id, "frame": 0, "expr": "r" }),
    );
    assert_eq!(
        w,
        json!({ "id": 1, "target": "r", "value": "(ref 1)" }),
        "{w}"
    );
    f.ok("debug_unbreak", json!({ "id": 1 }));
    let r = f.step(id, "continue").unwrap();
    assert_eq!(
        r["watch"],
        json!({ "id": 1, "target": "r", "old": "1", "new": "2" }),
        "{r}"
    );
    assert!(
        r["location"]["at"]
            .as_str()
            .unwrap()
            .starts_with("in bump:"),
        "{r}"
    );
    let l = f.ok("debug_breaks", json!({ "session": id }));
    assert_eq!(
        l,
        json!({ "breakpoints": [], "watches": [{ "id": 1, "target": "r", "value": "(ref 2)" }] }),
        "{l}"
    );
    // Without a session, only the breakpoints.
    assert_eq!(
        f.ok("debug_breaks", json!({})),
        json!({ "breakpoints": [] })
    );
    assert_eq!(
        f.ok("debug_unwatch", json!({ "session": id, "id": 1 })),
        json!({ "removed": true })
    );
    assert_eq!(
        f.err("debug_unwatch", json!({ "session": id, "id": 1 })),
        "debug.no_watch"
    );
    assert_eq!(f.step(id, "continue").unwrap()["value"], "3");
}

const FILL: &str = "(def fill (fn (a) (let ((u (array-set! 0 5 a)) (v (array-set! 2 7 a))) (array-length a))))\n\
                    (def run (fn (k) (let ((a (array-new 3 k)) (n (fill a))) n)))";

#[test]
fn an_element_watch_over_mcp() {
    let f = fx(FILL);
    f.ok("debug_break", json!({ "path": "fill" }));
    let id = f.start("(run 0)");
    f.step(id, "continue").unwrap();
    f.ok("debug_unbreak", json!({ "id": 1 }));
    let w = f.ok(
        "debug_watch",
        json!({ "session": id, "expr": "a", "index": 2 }),
    );
    assert_eq!(
        w,
        json!({ "id": 1, "target": "a", "index": 2, "value": "0" }),
        "{w}"
    );
    // The write at index 0 passes; the one at 2 stops.
    let r = f.step(id, "continue").unwrap();
    assert_eq!(
        r["watch"],
        json!({ "id": 1, "target": "a", "index": 2, "old": "0", "new": "7" }),
        "{r}"
    );
    assert_eq!(f.step(id, "continue").unwrap()["value"], "3");
}

/// A push stops a whole-Array watch with no `old` (there was no element there).
#[test]
fn a_push_stop_has_no_old() {
    let f = fx(
        "(def grow (fn (a) (let ((u (array-push! 9 a))) (array-length a))))\n\
         (def run (fn (k) (let ((a (array-new 1 k)) (n (grow a))) n)))",
    );
    f.ok("debug_break", json!({ "path": "grow" }));
    let id = f.start("(run 0)");
    f.step(id, "continue").unwrap();
    f.ok("debug_unbreak", json!({ "id": 1 }));
    f.ok("debug_watch", json!({ "session": id, "expr": "a" }));
    let r = f.step(id, "continue").unwrap();
    assert_eq!(
        r["watch"],
        json!({ "id": 1, "target": "a", "index": 1, "new": "9" }),
        "{r}"
    );
    assert_eq!(f.step(id, "continue").unwrap()["value"], "2");
}

/// `debug_watch`'s typing errors get `debug_eval`'s hint on the frame's type variables (D1.5).
#[test]
fn a_watch_in_a_polymorphic_frame_gets_the_instance_hint() {
    let f = fx("(def ap (fn (x f) (f x)))");
    let id = f.start("(ap 3 (fn (k) (+ k 1)))");
    f.ok("debug_break", json!({ "path": "ap" }));
    f.step(id, "continue").unwrap();
    let ds = f
        .call(
            "debug_watch",
            json!({ "session": id, "expr": "(array-new 1 (+ (f x) 1))" }),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "type.mismatch", "{ds:#?}");
    let hint = ds[0].hint.as_deref().unwrap_or_default();
    for part in ["`f`", "`ap`", "`b`", "is a function"] {
        assert!(hint.contains(part), "{part} not in {hint}");
    }
}

#[test]
fn the_wrong_watch_targets_are_refused() {
    let f = fx(FILL);
    f.ok("debug_break", json!({ "path": "fill" }));
    let id = f.start("(run 0)");
    f.step(id, "continue").unwrap();
    let watch = |frame: usize, expr: &str, index: Option<usize>| {
        let mut p = json!({ "session": id, "frame": frame, "expr": expr });
        if let Some(i) = index {
            p["index"] = json!(i);
        }
        f.call("debug_watch", p).unwrap_err()
    };
    // `k`, run's Int local: a local can't be rebound, so there is nothing to watch.
    let e = watch(1, "k", None);
    assert_eq!(e[0].code, "debug.watch_type", "{e:?}");
    assert!(e[0].message.contains("Int"), "{e:?}");
    assert_eq!(watch(0, "(ref 0)", Some(0))[0].code, "debug.watch_type");
    assert_eq!(watch(0, "(ref 0)", None)[0].code, "debug.watch_fresh");
    assert_eq!(watch(0, "a", Some(3))[0].code, "debug.watch_index");
    assert_eq!(watch(0, "(+ 1 true)", None)[0].code, "type.mismatch");
    // None was set.
    let l = f.ok("debug_breaks", json!({ "session": id }));
    assert_eq!(l["watches"], json!([]), "{l}");
    assert_eq!(
        f.err("debug_unwatch", json!({ "session": 99, "id": 1 })),
        "debug.no_session"
    );
    let l = f.ok("debug_breaks", json!({ "session": 99 }));
    assert_eq!(l["watches_error"]["code"], "debug.no_session", "{l}");
    assert!(
        l["breakpoints"].is_array() && l.get("watches").is_none(),
        "{l}"
    );
}

#[test]
fn a_watch_on_values_without_eq_says_it_did_not_compare() {
    let f = fx(
        "(def fns (fn (r) (let ((u (ref-set! (ref-get r) r))) ((ref-get r) 1))))\n\
         (def run (fn (k) (let ((r (ref (fn (x) (+ x k))))) (fns r))))",
    );
    f.ok("debug_break", json!({ "path": "fns" }));
    let id = f.start("(run 2)");
    f.step(id, "continue").unwrap();
    f.ok("debug_unbreak", json!({ "id": 1 }));
    f.ok("debug_watch", json!({ "session": id, "expr": "r" }));
    let r = f.step(id, "continue").unwrap();
    assert_eq!(r["watch"]["compared"], false, "{r}");
    assert_eq!(r["watch"]["why"], "no eq", "{r}");
    assert_eq!(r["watch"]["old"], r["watch"]["new"], "{r}");
    assert_eq!(f.step(id, "continue").unwrap()["value"], "3");
}

/// `debug_watch`, `debug_unwatch` and `debug_breaks {session}` on a session whose step runs.
#[test]
fn watch_calls_on_a_running_session_are_busy() {
    let f = pool_fx(2);
    f.call("define", json!({ "source": SPIN })).unwrap();
    let id = f.spin_session();
    let step = f.spawn(
        "debug_step",
        json!({ "session": id, "mode": "continue" }),
        Halt::new(),
    );
    f.until_busy(&id);
    f.until_running(1);
    for (tool, input) in [
        ("debug_watch", json!({ "session": id, "expr": "n" })),
        ("debug_unwatch", json!({ "session": id, "id": 1 })),
    ] {
        assert_eq!(f.code(tool, input), "debug.busy", "{tool}");
    }
    // The server's breakpoints still list, with why the session's watches don't.
    f.call("debug_breaks", json!({})).unwrap();
    let l = f.call("debug_breaks", json!({ "session": id })).unwrap();
    assert_eq!(l["breakpoints"], json!([]), "{l}");
    assert_eq!(l["watches_error"]["code"], "debug.busy", "{l}");
    assert!(l.get("watches").is_none(), "{l}");
    f.call("debug_end", json!({ "session": id })).unwrap();
    let r = join_within("the step", step).unwrap();
    assert_eq!(r["ended"], true, "{r}");
}

/// A cancelled `debug_watch` (its target's sub-run spins) sets no watch; the session stays
/// paused and usable.
#[test]
fn a_cancelled_debug_watch_sets_no_watch() {
    let f = pool_fx(2);
    f.call(
        "define",
        json!({ "source": format!("{SPIN}\n(def hold (fn (r) (ref-get r)))") }),
    )
    .unwrap();
    f.call("debug_break", json!({ "path": "hold" })).unwrap();
    let r = f
        .call(
            "debug_start",
            json!({ "expr": "(hold (ref 1))", "max_steps": 1_000_000_000u64, "timeout_ms": 60000 }),
        )
        .unwrap();
    let id = r["session"].clone();
    let r = f
        .call("debug_step", json!({ "session": id, "mode": "continue" }))
        .unwrap();
    assert_eq!(r["breakpoint"], json!({ "id": 1 }), "{r}");
    f.call("debug_unbreak", json!({ "id": 1 })).unwrap();
    let h = Halt::new();
    let watch = f.spawn(
        "debug_watch",
        json!({ "session": id, "expr": "(let ((u (spin 0))) r)" }),
        h.clone(),
    );
    f.until_busy(&id);
    f.until_running(1);
    h.request();
    let e = join_within("the watch", watch).unwrap_err();
    assert_eq!(e[0].code, "eval.cancelled", "{e:?}");
    let l = f.call("debug_breaks", json!({ "session": id })).unwrap();
    assert_eq!(l["watches"], json!([]), "{l}");
    // A watch set now works through the pool too.
    let w = f
        .call("debug_watch", json!({ "session": id, "expr": "r" }))
        .unwrap();
    assert_eq!(w["id"], 1, "{w}");
    let r = f
        .call("debug_step", json!({ "session": id, "mode": "continue" }))
        .unwrap();
    assert_eq!(r["value"], "1", "{r}");
}

/// A1 T7 (H-2): debug_start reaching todo code runs its stored version and says so in `notes`.
#[test]
fn debug_start_notes_stale_code() {
    let f = fx("(def sp (fn (c) (< c 5)))\n(def words (fn (s) (if (sp s) 0 1)))");
    f.ok(
        "update",
        json!({"name": "sp", "source": "(def sp (fn (c) 0))"}),
    );
    assert!(f.ok("todo", json!({})).to_string().contains("words"));
    let r = f.ok("debug_start", json!({ "expr": "(words 3)" }));
    let id = r["session"].as_u64().unwrap();
    let n = r["notes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|n| n["code"] == "eval.stale")
        .unwrap()
        .clone();
    assert!(
        n["message"]
            .as_str()
            .unwrap()
            .starts_with("`words` is in todo ("),
        "{r}"
    );
    f.ok("debug_end", json!({ "session": id }));
    // Code that reaches no todo name has no notes.
    let r = f.ok("debug_start", json!({ "expr": "(sp 1)" }));
    assert!(r.get("notes").is_none(), "{r}");
    f.ok("debug_end", json!({ "session": r["session"] }));
}

/// A1 T7: a replay of a property that reaches todo code carries the same note.
#[test]
fn debug_start_replay_notes_stale_code() {
    let f = fx(DEFS);
    f.ok("check", json!({}));
    f.ok(
        "update",
        json!({"name": "small", "source": "(def small (fn (n) 0))"}),
    );
    let todo = f.ok("todo", json!({})).to_string();
    assert!(todo.contains("all_small"), "{todo}");
    let r = f.ok(
        "debug_start",
        json!({ "replay": { "property": "all_small" } }),
    );
    let notes = r["notes"].as_array().unwrap_or_else(|| panic!("{r}"));
    assert!(notes.iter().any(|n| n["code"] == "eval.stale"), "{r}");
    f.ok("debug_end", json!({ "session": r["session"] }));
}
