//! Edit-and-continue over MCP (D2c Tasks 6–8): `debug_redefine`, called through
//! `tools::dispatch` on the worker as the server does, and the session's edits reaching
//! rewinds, forks, `debug_eval` and its breakpoints, and its commits. Every call is bounded by
//! `WAIT`; std is installed once for the whole binary.
#![allow(clippy::result_large_err)]

use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use alang_interp::Halt;
use alang_mcp::{Reply, Worker, tools};
use alang_syntax::Diagnostic;
use serde_json::{Value, json};

/// The longest any call may take before the test fails instead of hanging.
const WAIT: Duration = Duration::from_secs(120);

/// An image with std, made once for the whole binary: each fixture copies it (debug-test
/// hygiene: std installed once per test binary). Statics never drop, so it is one file at a
/// fixed path under the target's temporary directory, which each run replaces: it is built
/// in a temporary directory there (removed once built) and renamed into place, which is
/// atomic, so a concurrent run of this binary only ever copies a whole image.
fn template() -> &'static Path {
    static T: OnceLock<PathBuf> = OnceLock::new();
    T.get_or_init(|| {
        let tmp = Path::new(env!("CARGO_TARGET_TMPDIR"));
        let dir = tempfile::Builder::new()
            .prefix("alang-d2c-tpl-")
            .tempdir_in(tmp)
            .unwrap();
        let built = dir.path().join("code.db");
        let mut cb = alang_store::Codebase::open(&built).unwrap();
        cb.install(
            &alang_mcp::stdlib::std_bundle(),
            None,
            alang_mcp::stdlib::BUILTIN,
        )
        .unwrap();
        drop(cb);
        // Closed: SQLite's rollback journal leaves no side file.
        let p = tmp.join("alang-d2c-redefine-template.db");
        std::fs::rename(&built, &p).unwrap();
        p
    })
}

/// A codebase in a temporary directory, removed when dropped.
struct Fx {
    w: Worker,
    _dir: tempfile::TempDir,
}

/// A copy of the template image, with `defs` defined.
fn fx(defs: &str) -> Fx {
    let dir = tempfile::Builder::new()
        .prefix("alang-mcp-redefine-")
        .tempdir()
        .unwrap();
    let p = dir.path().join("code.db");
    std::fs::copy(template(), &p).unwrap();
    let w = Worker::open(p).unwrap();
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

const FG: &str = "(def f (fn (x) (+ x 1)))\n(def g (fn (y) (let ((a (f y))) (let ((b (f a))) b))))";

/// A small std function, `lib.std.int.abs`, and a user definition alpha-equivalent to it, so
/// both names share its hash (A16).
const STD_ALIAS_DEFS: &str = "(def my-alias : (-> Int (! [] Int)) (fn (y) (if (< y 0) (- 0 y) y)))";
const STD_NAME: &str = "lib.std.int.abs";
const STD_EXPR: &str = "(lib.std.int.abs (- 0 5))";
const STD_NEW: &str = "(def abs (fn (x) (* x 10)))";
const STD_EXPECTED: &str = "-50";

fn redefine(f: &Fx, id: u64, name: &str, src: &str) -> Reply {
    f.call_within(
        "debug_redefine",
        json!({"session": id, "name": name, "source": src}),
    )
}

/// Same type: new calls run the new code (A21), reply shape (B13).
#[test]
fn redefine_takes_effect_for_new_calls() {
    let f = fx(FG);
    let id = f.start("(g 10)");
    let r = redefine(&f, id, "f", "(def f (fn (x) (* x 2)))").unwrap();
    assert_eq!(r["live"], true, "{r}");
    assert_eq!(r["name"], "f", "{r}");
    assert_eq!(r["names"], json!(["f"]), "{r}");
    assert_eq!(r["type"], "(-> Int Int)", "{r}");
    let redirects = r["redirects"].as_array().unwrap();
    assert_eq!(redirects.len(), 1, "{r}");
    assert_eq!(redirects[0]["name"], "f", "{r}");
    assert_eq!(redirects[0]["to"], r["hash"], "{r}");
    assert!(
        redirects[0]["from"].as_str().unwrap().starts_with('#'),
        "{r}"
    );
    assert!(r["hash"].as_str().unwrap().starts_with('#'), "{r}");
    assert!(r.get("removed").is_none(), "{r}");
    // Live: the paused stop, reported again.
    assert!(r["location"]["at"].is_string(), "{r}");
    assert_eq!(f.step(id, "continue")["value"], "40");
}

/// A frame already running when the redefine comes finishes in the old code; the next call
/// runs the new code (A21).
#[test]
fn a_running_frame_finishes_the_old_code() {
    let f = fx(FG);
    let id = f.start("(g 10)");
    // In the first call of f: (f 10).
    step_into(&f, id, "f", "x");
    let r = redefine(&f, id, "f", "(def f (fn (x) (* x 2)))").unwrap();
    assert_eq!(r["live"], true, "{r}");
    assert_eq!(r["location"]["name"], "f", "{r}");
    // The old code gives (f 10) = 11, the new one (f 11) = 22.
    assert_eq!(f.step(id, "continue")["value"], "22");
}

/// Different type refused; the session is unchanged (A21).
#[test]
fn a_different_type_is_refused() {
    let f = fx(FG);
    let id = f.start("(g 10)");
    let e = redefine(&f, id, "f", "(def f (fn (x) \"a\"))").unwrap_err();
    assert_eq!(e[0].code, "debug.redefine_type", "{e:#?}");
    assert_eq!(f.step(id, "continue")["value"], "12");
}

/// Only `def` terms can be redefined (A22 d).
#[test]
fn a_data_type_is_refused() {
    let f = fx("(data Box (Box Int))\n(def un (fn (b) (match b ((Box n) n))))");
    let id = f.start("(un (Box 1))");
    let e = redefine(&f, id, "Box", "(data Box (Box Int Int))").unwrap_err();
    assert_eq!(e[0].code, "debug.redefine_kind", "{e:#?}");
}

/// A std target: redirected for this session, through every name sharing its hash, and every
/// such name listed (A16, A21).
#[test]
fn a_std_definition_can_be_redefined() {
    let f = fx(STD_ALIAS_DEFS);
    let id = f.start(STD_EXPR);
    let r = redefine(&f, id, STD_NAME, STD_NEW).unwrap();
    let names: Vec<&str> = r["names"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        names.contains(&STD_NAME) && names.contains(&"my-alias"),
        "{names:?}"
    );
    // The user's name for the same member runs the new code too.
    let v = f.ok(
        "debug_eval",
        json!({"session": id, "frame": 0, "expr": "(my-alias (- 0 5))"}),
    );
    assert_eq!(v["value"], STD_EXPECTED, "{v}");
    assert_eq!(f.step(id, "continue")["value"], STD_EXPECTED);
    // Session-only: a new session runs the stored code.
    let other = f.start(STD_EXPR);
    assert_eq!(f.step(other, "continue")["value"], "5");
}

/// Chain, then back: redirect removed (A21).
#[test]
fn a_chain_then_back_removes_the_redirect() {
    let f = fx(FG);
    let id = f.start("(g 10)");
    let first = redefine(&f, id, "f", "(def f (fn (x) (* x 2)))").unwrap();
    let second = redefine(&f, id, "f", "(def f (fn (x) (* x 3)))").unwrap();
    // The redirect is from the original, to the latest version.
    assert_eq!(
        second["redirects"][0]["from"],
        first["redirects"][0]["from"]
    );
    assert_eq!(second["redirects"][0]["to"], second["hash"]);
    let back = redefine(&f, id, "f", "(def f (fn (x) (+ x 1)))").unwrap();
    assert_eq!(back["removed"], true, "{back}");
    assert_eq!(back["redirects"], json!([]), "{back}");
    assert_eq!(back["hash"], first["redirects"][0]["from"], "{back}");
    assert_eq!(f.step(id, "continue")["value"], "12");
}

/// Rewind after redefine runs the new code; fork inherits (A21). A run that ended takes the
/// redefine as not live (A22 b).
#[test]
fn rewind_and_fork_keep_the_redirects() {
    let f = fx(FG);
    let id = f.start("(g 10)");
    f.ok("debug_snapshot", json!({"session": id, "name": "a"}));
    assert_eq!(f.step(id, "continue")["value"], "12");
    let r = redefine(&f, id, "f", "(def f (fn (x) (* x 2)))").unwrap();
    assert_eq!(r["live"], false, "{r}");
    // The program had ended: the session lives on only for its snapshots.
    assert_eq!(r["ended"], true, "{r}");
    assert!(r.get("location").is_none(), "{r}");
    let fork = f.ok("debug_fork", json!({"session": id, "snapshot": "a"}));
    let fid = fork["session"].as_u64().unwrap();
    assert_eq!(f.step(fid, "continue")["value"], "40");
    f.ok("debug_rewind", json!({"session": id, "snapshot": "a"}));
    assert_eq!(f.step(id, "continue")["value"], "40");
}

/// A fork of a session that redefined, and then redefines itself, leaves the parent's code
/// alone (A18: edits are per session).
#[test]
fn a_fork_redefines_on_its_own() {
    let f = fx(FG);
    let id = f.start("(g 10)");
    redefine(&f, id, "f", "(def f (fn (x) (* x 2)))").unwrap();
    f.ok("debug_snapshot", json!({"session": id, "name": "a"}));
    let fid = f.ok("debug_fork", json!({"session": id, "snapshot": "a"}))["session"]
        .as_u64()
        .unwrap();
    redefine(&f, fid, "f", "(def f (fn (x) (* x 3)))").unwrap();
    assert_eq!(f.step(fid, "continue")["value"], "90");
    assert_eq!(f.step(id, "continue")["value"], "40");
}

/// A fork's override in a frame of new code types there (B3 over MCP).
#[test]
fn a_fork_override_types_in_new_code() {
    let f = fx(FG);
    let id = f.start("(g 10)");
    redefine(&f, id, "f", "(def f (fn (x) (let ((k 7)) (* x k))))").unwrap();
    let at = step_into(&f, id, "f", "k");
    assert!(at["location"].is_object(), "{at}");
    f.ok("debug_snapshot", json!({"session": id, "name": "a"}));
    let fork = f.ok(
        "debug_fork",
        json!({"session": id, "snapshot": "a", "set": {"k": "100"}}),
    );
    assert_eq!(fork["set"]["k"], "100", "{fork}");
    let fid = fork["session"].as_u64().unwrap();
    // (f 10) gives 1000, then (f 1000) gives 7000.
    assert_eq!(f.step(fid, "continue")["value"], "7000");
}

/// A holed body faults eval.hole when called (A21).
#[test]
fn a_holed_body_faults_eval_hole() {
    let f = fx(FG);
    let id = f.start("(g 10)");
    redefine(&f, id, "f", "(def f (fn (x) ?))").unwrap();
    assert_eq!(f.step(id, "continue")["fault"]["code"], "eval.hole");
}

/// Steps `id` until it pauses in a frame of `def` where `local` is in scope; gives that stop.
fn step_into(f: &Fx, id: u64, def: &str, local: &str) -> Value {
    for _ in 0..200 {
        let at = f.step(id, "step");
        assert!(at.get("value").is_none(), "the run ended first: {at}");
        if at["location"]["name"] == def {
            let frames = f.ok("debug_frames", json!({"session": id}));
            let locals = &frames["tasks"][0]["frames"][0]["locals"];
            if locals.to_string().contains(&format!("\"{local}\"")) {
                return at;
            }
        }
    }
    panic!("never paused in {def} with {local}");
}

/// debug_eval in a frame of the new code (B3 over MCP): its own locals type there.
#[test]
fn eval_works_in_new_code_over_mcp() {
    let f = fx(FG);
    let id = f.start("(g 10)");
    redefine(&f, id, "f", "(def f (fn (x) (let ((k 7)) (* x k))))").unwrap();
    step_into(&f, id, "f", "k");
    let v = f.ok(
        "debug_eval",
        json!({"session": id, "frame": 0, "expr": "(+ x k)"}),
    );
    assert_eq!(v["value"], "17", "{v}");
}

/// A watch typed in a frame of new code (B3 over MCP).
#[test]
fn watch_works_in_new_code_over_mcp() {
    let f = fx("(def f (fn (x) (ref-get (ref (+ x 1)))))\n(def g (fn (y) (f y)))");
    let id = f.start("(g 10)");
    let src = "(def f (fn (x) (let ((r (ref x)) (u (ref-set! (+ x 5) r))) (ref-get r))))";
    redefine(&f, id, "f", src).unwrap();
    step_into(&f, id, "f", "r");
    let w = f.ok(
        "debug_watch",
        json!({"session": id, "frame": 0, "expr": "r"}),
    );
    assert_eq!(w["value"], "(ref 10)", "{w}");
    let hit = f.step(id, "continue");
    assert_eq!(hit["watch"]["new"], "15", "{hit}");
}

/// A breakpoint condition still types and runs after a redefine has relinked the session's
/// program (its conditions were dropped with the old program, B9): `g` is stored code, so
/// its condition types in the stored member.
#[test]
fn a_condition_still_types_after_a_redefine() {
    let f = fx("(def f (fn (x) (+ x 1)))\n(def g (fn (y) (+ (f y) (f (+ y 1)))))");
    let id = f.start("(g 10)");
    redefine(&f, id, "f", "(def f (fn (x) (* x 2)))").unwrap();
    let b = f.ok("debug_break", json!({"path": "g", "when": "(> y 5)"}));
    assert!(b.get("orphaned").is_none(), "{b}");
    let hit = f.step(id, "continue");
    assert_eq!(hit["breakpoint"]["id"], b["id"], "{hit}");
    assert!(hit["breakpoint"].get("errors").is_none(), "{hit}");
    assert_eq!(f.step(id, "continue")["value"], "42");
}

/// Requests its halt when dropped.
struct HaltOnDrop(Halt);

impl Drop for HaltOnDrop {
    fn drop(&mut self) {
        self.0.request();
    }
}

/// A busy session refuses; an unknown session as `get` says.
#[test]
fn busy_and_unknown_sessions_are_refused() {
    let f = fx("(def f (fn (x) x))\n(def spin (fn (n) (spin (+ n 1))))");
    assert_eq!(
        redefine(&f, 99, "f", "(def f (fn (x) x))").unwrap_err()[0].code,
        "debug.no_session"
    );
    let r = f.ok(
        "debug_start",
        json!({ "expr": "(spin 0)", "max_steps": 1_000_000_000u64, "timeout_ms": 60000 }),
    );
    let id = r["session"].as_u64().unwrap();
    let h = Halt::new();
    // A failed assertion below still pauses the spinning step.
    let _stop = HaltOnDrop(h.clone());
    let (w, halt) = (f.w.clone(), h.clone());
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let input = json!({ "session": id, "mode": "continue" });
        let _ = tx.send(w.request_blocking(move |st| tools::route(st, "debug_step", input, halt)));
    });
    f.wait_running();
    assert_eq!(
        redefine(&f, id, "f", "(def f (fn (x) (+ x 1)))").unwrap_err()[0].code,
        "debug.busy"
    );
    h.request();
    let r = rx
        .recv_timeout(WAIT)
        .expect("the step replies")
        .unwrap_or_else(|ds| panic!("{ds:?}"));
    assert_eq!(r["interrupted"], true, "{r}");
}

/// `commit: false` is the default: the store is untouched, so other sessions are not stale.
#[test]
fn without_commit_the_store_is_untouched() {
    let f = fx(FG);
    let (id, other) = (f.start("(g 10)"), f.start("(g 10)"));
    let r = f.ok(
        "debug_redefine",
        json!({"session": id, "name": "f", "source": "(def f (fn (x) (* x 2)))", "commit": false}),
    );
    assert_eq!(r["live"], true, "{r}");
    assert!(r.get("commit").is_none() && r.get("commit_refused").is_none());
    assert_eq!(f.step(other, "continue")["value"], "12");
    assert_eq!(f.ok("eval", json!({"expr": "(g 10)"}))["value"], "12");
}

/// `debug_redefine` with `commit: true`.
fn commit(f: &Fx, id: u64, name: &str, src: &str) -> Value {
    f.ok(
        "debug_redefine",
        json!({"session": id, "name": name, "source": src, "commit": true}),
    )
}

/// A successful commit runs `update` (todo/checks in the reply), keeps this session live
/// (its redirects and snapshots usable), and makes every other session stale (A19, A21).
#[test]
fn a_commit_keeps_this_session_and_stales_the_others() {
    let f = fx(FG);
    let (a, other) = (f.start("(g 10)"), f.start("(g 10)"));
    f.ok("debug_snapshot", json!({"session": a, "name": "s"}));
    let r = commit(&f, a, "f", "(def f (fn (x) (* x 2)))");
    assert!(r["commit"]["moved"].as_array().is_some(), "{r}");
    assert!(r["commit"]["todo"].as_array().is_some(), "{r}");
    assert!(r.get("commit_refused").is_none(), "{r}");
    assert_eq!(r["live"], true, "{r}");
    // Not in a recursive group: the committed member is the session's new code.
    let moved = r["commit"]["moved"].as_array().unwrap();
    let committed = moved.iter().find(|m| m["name"] == "f").expect("f moved");
    assert!(same_member(&committed["new"], &r["hash"]), "{r}");
    // The commit's members are short, as `update` replies (A1 T9), and the new code's `hash`
    // is the committed member's short hash.
    assert!(committed["new"].as_str().unwrap().len() < 64, "{r}");
    assert_eq!(
        r["hash"],
        json!(format!("#{}", committed["new"].as_str().unwrap()))
    );
    assert_eq!(f.step(a, "continue")["value"], "40");
    f.ok("debug_rewind", json!({"session": a, "snapshot": "s"}));
    assert_eq!(f.step(a, "continue")["value"], "40");
    assert_eq!(
        f.err("debug_step", json!({"session": other, "mode": "continue"}))
            .code,
        "debug.stale"
    );
    // The store has the new code.
    assert_eq!(f.ok("eval", json!({"expr": "(g 10)"}))["value"], "40");
}

/// A refused commit (a std name is read-only) keeps the redirect session-only (A19).
#[test]
fn a_refused_commit_keeps_the_redirect_session_only() {
    let f = fx(STD_ALIAS_DEFS);
    let (a, other) = (f.start(STD_EXPR), f.start(STD_EXPR));
    let r = commit(&f, a, STD_NAME, STD_NEW);
    assert!(r["commit_refused"][0]["code"].is_string(), "{r}");
    assert!(r.get("commit").is_none(), "{r}");
    assert_eq!(r["redirects"].as_array().unwrap().len(), 1, "{r}");
    assert_eq!(f.step(a, "continue")["value"], STD_EXPECTED);
    // Nothing changed in the store: the other session is not stale.
    assert_eq!(f.step(other, "continue")["value"], "5");
}

/// After a commit, a second redefine by the same name continues the session's chain, and a
/// breakpoint the registry moved to the committed member still hits here (B12).
#[test]
fn after_a_commit_the_name_still_continues_the_chain() {
    let f = fx("(def f (fn (x) (+ x 1)))\n(def g (fn (y) (f y)))");
    let a = f.start("(g 10)");
    let first = commit(&f, a, "f", "(def f (fn (x) (* x 2)))");
    assert!(first["commit"].is_object(), "{first}");
    let bid = f.ok("debug_break", json!({"path": "f"}))["id"].clone();
    let r = f.ok(
        "debug_redefine",
        json!({"session": a, "name": "f", "source": "(def f (fn (x) (* x 3)))"}),
    );
    assert_eq!(r["redirects"].as_array().unwrap().len(), 1, "{r}");
    // From the session's original f, as before the commit.
    assert_eq!(r["redirects"][0]["from"], first["redirects"][0]["from"]);
    assert_eq!(f.step(a, "continue")["breakpoint"]["id"], bid);
    assert_eq!(f.step(a, "continue")["value"], "30");
}

/// After a commit, a breakpoint on the committed member, which is also the session's latest
/// version, applies as it is: no retarget is reported (B11). Redefining back to the code the
/// session started with removes the redirect, with the original's hash, and the breakpoint
/// the registry holds on the committed member follows the session's code back.
#[test]
fn after_a_commit_the_committed_member_is_the_latest() {
    let f = fx("(def f (fn (x) (+ x 1)))\n(def g (fn (y) (f y)))");
    let a = f.start("(g 10)");
    let first = commit(&f, a, "f", "(def f (fn (x) (* x 2)))");
    let bid = f.ok("debug_break", json!({"path": "f"}))["id"].clone();
    let listed = f.ok("debug_breaks", json!({"session": a}));
    assert!(
        listed["breakpoints"][0].get("session").is_none(),
        "{listed}"
    );
    assert_eq!(listed["redirects"], first["redirects"], "{listed}");
    let back = f.ok(
        "debug_redefine",
        json!({"session": a, "name": "f", "source": "(def f (fn (x) (+ x 1)))"}),
    );
    assert_eq!(back["removed"], true, "{back}");
    assert_eq!(back["redirects"], json!([]), "{back}");
    assert_eq!(back["hash"], first["redirects"][0]["from"], "{back}");
    let listed = f.ok("debug_breaks", json!({"session": a}));
    assert_eq!(
        listed["breakpoints"][0]["session"]["moved_to"], back["hash"],
        "{listed}"
    );
    assert_eq!(f.step(a, "continue")["breakpoint"]["id"], bid);
    assert_eq!(f.step(a, "continue")["value"], "11");
}

/// Whether `full` (a member as `update` prints it, `HASH` or `HASH:N`) is `short` (as
/// `debug_redefine` prints it, `#SHORT` or `#SHORT:N`).
fn same_member(full: &Value, short: &Value) -> bool {
    let (full, short) = (full.as_str().unwrap(), short.as_str().unwrap());
    let split = |m: &str| {
        let (h, i) = m.split_once(':').unwrap_or((m, "0"));
        (h.trim_start_matches('#').to_string(), i.to_string())
    };
    let ((fh, fi), (sh, si)) = (split(full), split(short));
    fh.starts_with(&sh) && fi == si
}

/// Two definitions calling each other: a recursive group.
const EVOD: &str = "(def ev (fn (n) (if (< n 1) true (od (- n 1)))))\n\
                    (def od (fn (n) (if (< n 1) false (ev (- n 1)))))\n\
                    (def use (fn (n) (ev n)))";

/// A committed member of a recursive group is checked with its siblings, so its hash is not the
/// session's new code's: the commit's aliases still take the registry's breakpoints, moved
/// onto the committed group, to the session's code (B12).
#[test]
fn a_commit_in_a_recursive_group_keeps_breakpoints_working() {
    let f = fx(EVOD);
    let ev = f.ok("debug_break", json!({"path": "ev"}))["id"].clone();
    let od = f.ok("debug_break", json!({"path": "od"}))["id"].clone();
    let a = f.start("(use 2)");
    // Kept open by its snapshot once its program ends.
    f.ok("debug_snapshot", json!({"session": a, "name": "s"}));
    let src = "(def ev (fn (n) (if (< n 1) false (od (- n 1)))))";
    let r = commit(&f, a, "ev", src);
    let moved = r["commit"]["moved"].as_array().unwrap();
    let committed = moved.iter().find(|m| m["name"] == "ev").expect("ev moved");
    assert!(!same_member(&committed["new"], &r["hash"]), "{r}");
    // The new ev, then the stored od, then the new ev again: (use 2) is false.
    for id in [&ev, &od, &ev] {
        let hit = f.step(a, "continue");
        assert_eq!(&hit["breakpoint"]["id"], id, "{hit}");
    }
    assert_eq!(f.step(a, "continue")["value"], "false");
    // Another redefine by the name continues the session's chain.
    let again = f.ok(
        "debug_redefine",
        json!({"session": a, "name": "ev", "source": "(def ev (fn (n) (< n 1)))"}),
    );
    assert_eq!(again["redirects"][0]["from"], r["redirects"][0]["from"]);
}

/// The template copy is a working image with std: a std name resolves.
#[test]
fn the_template_copy_has_std() {
    let f = fx("");
    let v = f.ok("eval", json!({"expr": "(lib.std.int.max 2 3)"}));
    assert_eq!(v["value"], "3", "{v}");
}

/// An `if` whose `else` branch the first redefinition below keeps and the second drops.
const IF_FG: &str = "(def f (fn (x) (if (< x 0) 0 (+ x 1))))\n(def g (fn (y) (f y)))";

/// A breakpoint whose path still exists moves into the new code in this session; another
/// session keeps it on the old code (A17, A21). `debug_breaks {session}` shows each
/// session's view and its redirects (A22 e, f).
#[test]
fn a_breakpoint_moves_in_this_session_only() {
    let f = fx(IF_FG);
    let b = f.ok("debug_break", json!({"path": "f/body/fn-body/else"}));
    let bid = b["id"].as_u64().unwrap();
    let (a, other) = (f.start("(g 10)"), f.start("(g 10)"));
    let r = redefine(&f, a, "f", "(def f (fn (x) (if (< x 0) 1 (* x 2))))").unwrap();
    assert_eq!(r["breakpoints"]["moved"], json!([bid]), "{r}");
    assert_eq!(r["breakpoints"]["orphaned"], json!([]), "{r}");
    let listed = f.ok("debug_breaks", json!({"session": a}));
    assert_eq!(
        listed["breakpoints"][0]["session"]["moved_to"], r["hash"],
        "{listed}"
    );
    assert_eq!(listed["redirects"], r["redirects"], "{listed}");
    assert_eq!(listed["redirects"].as_array().unwrap().len(), 1);
    let plain = f.ok("debug_breaks", json!({"session": other}));
    assert!(plain["breakpoints"][0].get("session").is_none(), "{plain}");
    // A session without redirects lists none.
    assert!(plain.get("redirects").is_none(), "{plain}");
    // Without `session`, the registry alone.
    assert!(f.ok("debug_breaks", json!({})).get("redirects").is_none());
    let hit = f.step(a, "continue");
    assert_eq!(hit["breakpoint"]["id"], bid, "{hit}");
    assert_eq!(f.step(a, "continue")["value"], "20");
    let hit2 = f.step(other, "continue");
    assert_eq!(hit2["breakpoint"]["id"], bid, "{hit2}");
    assert_eq!(f.step(other, "continue")["value"], "11");
}

/// A path the new code lacks: orphaned in this session, still hit elsewhere (A17). Once the
/// session has ended, `debug_breaks {session}` has no view of it: `watches_error` says why.
#[test]
fn a_missing_path_orphans_in_this_session_only() {
    let f = fx(IF_FG);
    let bid = f.ok("debug_break", json!({"path": "f/body/fn-body/else"}))["id"]
        .as_u64()
        .unwrap();
    let (a, other) = (f.start("(g 10)"), f.start("(g 10)"));
    let r = redefine(&f, a, "f", "(def f (fn (x) (* x 2)))").unwrap();
    assert_eq!(r["breakpoints"]["moved"], json!([]), "{r}");
    assert_eq!(r["breakpoints"]["orphaned"][0]["id"], bid, "{r}");
    assert!(r["breakpoints"]["orphaned"][0]["why"].is_string(), "{r}");
    let listed = f.ok("debug_breaks", json!({"session": a}));
    assert!(
        listed["breakpoints"][0]["session"]["orphaned"].is_string(),
        "{listed}"
    );
    // The registry's own entry is not orphaned.
    assert!(
        listed["breakpoints"][0].get("orphaned").is_none(),
        "{listed}"
    );
    assert_eq!(f.step(a, "continue")["value"], "20");
    assert_eq!(f.step(other, "continue")["breakpoint"]["id"], bid);
    let gone = f.ok("debug_breaks", json!({"session": a}));
    assert_eq!(gone["watches_error"]["code"], "debug.ended", "{gone}");
    assert!(gone.get("redirects").is_none(), "{gone}");
    assert!(gone["breakpoints"][0].get("session").is_none(), "{gone}");
}

/// Breakpoint paths resolve in the stored code (B11): a path only this session's new code has
/// is refused by `debug_break` (`debug.no_path`). A breakpoint set after the redefine on a path
/// both have stops in the new code here, as one set before it would.
#[test]
fn a_breakpoint_set_after_a_redefine_applies_to_the_new_code() {
    let f = fx("(def f (fn (x) (+ x 1)))\n(def g (fn (y) (f y)))");
    let a = f.start("(g 10)");
    redefine(&f, a, "f", "(def f (fn (x) (let ((k 3)) (* x k))))").unwrap();
    let e = f.err(
        "debug_break",
        json!({"path": "f/body/fn-body/let-body", "when": "(> k 2)"}),
    );
    assert_eq!(e.code, "debug.no_path", "{e:?}");
    let bid = f.ok("debug_break", json!({"path": "f", "when": "(> x 2)"}))["id"].clone();
    let hit = f.step(a, "continue");
    assert_eq!(hit["breakpoint"]["id"], bid, "{hit}");
    assert_eq!(f.step(a, "continue")["value"], "30");
}

/// A fork starts with the breakpoints retargeted for the edits it inherits (B11, A18): the
/// moved breakpoint stops in the new code there, from its first step.
#[test]
fn a_fork_starts_with_retargeted_breakpoints() {
    let f = fx(IF_FG);
    let bid = f.ok("debug_break", json!({"path": "f/body/fn-body/else"}))["id"].clone();
    let id = f.start("(g 10)");
    redefine(&f, id, "f", "(def f (fn (x) (if (< x 0) 1 (* x 2))))").unwrap();
    f.ok("debug_snapshot", json!({"session": id, "name": "a"}));
    let fid = f.ok("debug_fork", json!({"session": id, "snapshot": "a"}))["session"]
        .as_u64()
        .unwrap();
    let listed = f.ok("debug_breaks", json!({"session": fid}));
    assert!(
        listed["breakpoints"][0]["session"]["moved_to"].is_string(),
        "{listed}"
    );
    let hit = f.step(fid, "continue");
    assert_eq!(hit["breakpoint"]["id"], bid, "{hit}");
    assert_eq!(f.step(fid, "continue")["value"], "20");
}

/// A breakpoint moved into the new code does not stop in a frame still running the old code
/// (A15, A17): the frame paused in the old `f` finishes there without stopping at its `else`.
#[test]
fn a_moved_breakpoint_does_not_stop_in_an_old_frame() {
    let f = fx(IF_FG);
    let id = f.start("(g 10)");
    step_into(&f, id, "f", "x");
    let bid = f.ok("debug_break", json!({"path": "f/body/fn-body/else"}))["id"].clone();
    let r = redefine(&f, id, "f", "(def f (fn (x) (if (< x 0) 1 (* x 2))))").unwrap();
    assert_eq!(r["breakpoints"]["moved"], json!([bid]), "{r}");
    // The old frame gives (f 10) = 11, and nothing calls f again.
    let end = f.step(id, "continue");
    assert_eq!(end["value"], "11", "{end}");
}

/// A `when` that no longer types in the new code orphans the breakpoint in this session only
/// (B11): the new code names its parameter `y`.
#[test]
fn a_when_that_no_longer_types_orphans_in_this_session() {
    let f = fx(IF_FG);
    let bid = f.ok(
        "debug_break",
        json!({"path": "f/body/fn-body/else", "when": "(> x 1)"}),
    )["id"]
        .clone();
    let (a, other) = (f.start("(g 10)"), f.start("(g 10)"));
    let r = redefine(&f, a, "f", "(def f (fn (y) (if (< y 0) 1 (* y 2))))").unwrap();
    assert_eq!(r["breakpoints"]["orphaned"][0]["id"], bid, "{r}");
    let why = r["breakpoints"]["orphaned"][0]["why"].as_str().unwrap();
    assert!(why.contains("no longer types"), "{why}");
    assert_eq!(f.step(a, "continue")["value"], "20");
    assert_eq!(f.step(other, "continue")["breakpoint"]["id"], bid);
}

/// New code alpha-equal to a stored member the session's program has (`h`) runs as that
/// member: a moved breakpoint's map, and probes in its frames, are the stored member's, with
/// its names (B3, B7). Being that member, the breakpoint stops in `h`'s own calls too.
#[test]
fn new_code_alpha_equal_to_a_stored_member_is_that_member() {
    let f = fx("(def f (fn (x) (+ x 1)))\n(def h (fn (z) (* z 2)))\n(def g (fn (y) (f y)))");
    let bid = f.ok("debug_break", json!({"path": "f/body/fn-body"}))["id"].clone();
    let id = f.start("(let ((a (g 10))) (+ a (h 1)))");
    let r = redefine(&f, id, "f", "(def f (fn (x) (* x 2)))").unwrap();
    assert_eq!(r["breakpoints"]["moved"], json!([bid]), "{r}");
    let hit = f.step(id, "continue");
    assert_eq!(hit["breakpoint"]["id"], bid, "{hit}");
    assert_eq!(hit["location"]["name"], "h", "{hit}");
    let v = f.ok(
        "debug_eval",
        json!({"session": id, "frame": 0, "expr": "z"}),
    );
    assert_eq!(v["value"], "10", "{v}");
    // The expression's own call of h.
    let again = f.step(id, "continue");
    assert_eq!(again["breakpoint"]["id"], bid, "{again}");
    assert_eq!(f.step(id, "continue")["value"], "22");
}

/// A redefine through one name of a member moves a breakpoint set through another name of it
/// (A16, B11): `a` and `b` share a hash.
#[test]
fn a_redefine_through_an_alias_moves_the_other_name_s_breakpoint() {
    let f = fx("(def a (fn (n) (* n 2)))\n(def b (fn (n) (* n 2)))\n(def g (fn (y) (a y)))");
    let bid = f.ok("debug_break", json!({"path": "b"}))["id"].clone();
    let id = f.start("(g 10)");
    let r = redefine(&f, id, "a", "(def a (fn (n) (* n 3)))").unwrap();
    assert_eq!(r["names"], json!(["a", "b"]), "{r}");
    assert_eq!(r["breakpoints"]["moved"], json!([bid]), "{r}");
    assert_eq!(f.step(id, "continue")["breakpoint"]["id"], bid);
    assert_eq!(f.step(id, "continue")["value"], "30");
}

/// The kept session moves to the commit's generation (B12): a breakpoint condition its next
/// step types is typed at the image as it is now, not refused as stale.
#[test]
fn a_condition_types_after_a_commit() {
    let f = fx("(def f (fn (x) (+ x 1)))\n(def g (fn (y) (+ (f y) (f (+ y 1)))))");
    let a = f.start("(g 10)");
    commit(&f, a, "f", "(def f (fn (x) (* x 2)))");
    let b = f.ok("debug_break", json!({"path": "f", "when": "(> x 10)"}));
    let hit = f.step(a, "continue");
    assert_eq!(hit["breakpoint"]["id"], b["id"], "{hit}");
    assert!(hit["breakpoint"].get("errors").is_none(), "{hit}");
    assert_eq!(f.step(a, "continue")["value"], "42");
}

/// After a commit in a recursive group, a second redefine of the committed member is checked
/// alone, so it calls the committed sibling; that sibling continues the session's original
/// (B12), so the call still reaches the session's code, which recurses into the latest code
/// (A15): `(use 4)` is `true` with the second definition.
#[test]
fn a_redefine_after_a_group_commit_calls_the_session_s_sibling() {
    let f = fx(EVOD);
    let a = f.start("(use 4)");
    f.ok("debug_snapshot", json!({"session": a, "name": "s"}));
    let r = commit(
        &f,
        a,
        "ev",
        "(def ev (fn (n) (if (< n 1) false (od (- n 1)))))",
    );
    assert!(r["commit"].is_object(), "{r}");
    redefine(
        &f,
        a,
        "ev",
        "(def ev (fn (n) (if (< n 1) true (od (- n 1)))))",
    )
    .unwrap();
    f.ok("debug_rewind", json!({"session": a, "snapshot": "s"}));
    let v = f.step(a, "continue");
    assert_eq!(v["value"], "true", "{v}");
}

/// The same without a commit: the chain alone gives `true` (the control for the test above).
#[test]
fn a_second_redefine_in_a_group_without_a_commit() {
    let f = fx(EVOD);
    let a = f.start("(use 4)");
    f.ok("debug_snapshot", json!({"session": a, "name": "s"}));
    redefine(
        &f,
        a,
        "ev",
        "(def ev (fn (n) (if (< n 1) false (od (- n 1)))))",
    )
    .unwrap();
    redefine(
        &f,
        a,
        "ev",
        "(def ev (fn (n) (if (< n 1) true (od (- n 1)))))",
    )
    .unwrap();
    f.ok("debug_rewind", json!({"session": a, "snapshot": "s"}));
    assert_eq!(f.step(a, "continue")["value"], "true");
}

/// A sibling redefined in the session only, then a group member committed: the committed
/// group holds the stored sibling, but a `debug_eval` naming it runs the session's (B12).
/// In the session `(od 0)` is `true`; the stored `od` gives `false`.
#[test]
fn an_eval_naming_a_committed_sibling_runs_the_session_s_code() {
    let f = fx(EVOD);
    let a = f.start("(use 4)");
    redefine(
        &f,
        a,
        "od",
        "(def od (fn (n) (if (< n 1) true (ev (- n 1)))))",
    )
    .unwrap();
    let r = commit(
        &f,
        a,
        "ev",
        "(def ev (fn (n) (if (< n 2) true (od (- n 1)))))",
    );
    assert!(r["commit"].is_object(), "{r}");
    let v = f.ok(
        "debug_eval",
        json!({"session": a, "task": 0, "frame": 0, "expr": "(od 0)"}),
    );
    assert_eq!(v["value"], "true", "{v}");
}

/// A dependent the commit moved continues the session's original (B12): redefining it by its
/// name continues that chain, and an eval naming it, and the run, both run the new code.
#[test]
fn a_redefined_dependent_of_a_commit_runs_everywhere() {
    let f = fx("(def f (fn (x) (+ x 1)))\n(def g (fn (y) (f y)))");
    let a = f.start("(g 10)");
    let r = commit(&f, a, "f", "(def f (fn (x) (* x 2)))");
    assert!(r["commit"].is_object(), "{r}");
    redefine(&f, a, "g", "(def g (fn (y) (+ 1000 (f y))))").unwrap();
    let v = f.ok(
        "debug_eval",
        json!({"session": a, "task": 0, "frame": 0, "expr": "(g 1)"}),
    );
    assert_eq!(v["value"], "1002", "{v}");
    assert_eq!(f.step(a, "continue")["value"], "1020");
}

/// After a commit, the paused run itself takes the aliases' routes (B12): a breakpoint
/// condition, typed against the program the run runs, that names a committed sibling runs
/// the session's code. In the session `(od 0)` is `true`; the stored `od` gives `false`.
#[test]
fn a_condition_naming_a_committed_sibling_runs_the_session_s_code() {
    let f = fx(EVOD);
    let a = f.start("(use 4)");
    redefine(
        &f,
        a,
        "od",
        "(def od (fn (n) (if (< n 1) true (ev (- n 1)))))",
    )
    .unwrap();
    let r = commit(
        &f,
        a,
        "ev",
        "(def ev (fn (n) (if (< n 2) true (od (- n 1)))))",
    );
    assert!(r["commit"].is_object(), "{r}");
    let b = f.ok("debug_break", json!({"path": "ev", "when": "(od 0)"}));
    let hit = f.step(a, "continue");
    assert_eq!(hit["breakpoint"]["id"], b["id"], "{hit}");
    assert!(hit["breakpoint"].get("errors").is_none(), "{hit}");
}

/// A moved breakpoint's `when` is typed in the new code (B11), and `debug_breaks {session}`
/// says how there (`"typing"` under `"session"`): `y` is the parameter's type `a` in the
/// stored code (typed per hit), an `Int` in the new code (typed once).
#[test]
fn a_moved_breakpoint_shows_its_typing_in_the_new_code() {
    let f = fx("(def p (fn (x) (let ((y x)) y)))\n(def run (fn (k) (p k)))");
    let b = f.ok(
        "debug_break",
        json!({"path": "p/body/fn-body/let-body", "when": "(> y 1)"}),
    );
    assert_eq!(b["typing"], "per_hit", "{b}");
    let a = f.start("(run 5)");
    redefine(&f, a, "p", "(def p (fn (x) (let ((y 5)) x)))").unwrap();
    let l = f.ok("debug_breaks", json!({"session": a}));
    let b = &l["breakpoints"][0];
    assert_eq!(b["typing"], "per_hit", "{l}");
    assert_eq!(b["session"]["typing"], "once", "{l}");
    assert!(b["session"]["moved_to"].is_string(), "{l}");
}
