//! The network policy of MCP runs (N4 plan A3, A20): `eval` and debug sessions reach only
//! loopback unless the server runs with `--allow-net`. Loopback only: 192.0.2.1 (TEST-NET-1) is
//! a literal the policy refuses before any syscall, and nothing connects anywhere external.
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

fn fx(allow_net: bool) -> Fx {
    let dir = std::env::temp_dir().join(format!(
        "alang-mcp-net-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let w = Worker::open_with(
        dir.join("code.db"),
        Options {
            allow_net,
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

/// An echo server that serves one connection, and helpers.
const ECHO: &str = "\
(def port-of (fn (l) (match (listener-addr l) ((Pair h p) p))))\n\
(def echo-one (fn (l) (match (tcp-accept l) ((Err e) unit) ((Ok c) (echo-loop c)))))\n\
(def echo-loop (fn (c) (match (tcp-read 4096 c) ((Err e) unit) ((Ok b) (if (eq (bytes-length b) 0) (let ((x (tcp-shutdown c))) unit) (match (tcp-write b c) ((Ok u) (echo-loop c)) ((Err e) unit)))))))\n\
(def read-all (fn (c acc) (match (tcp-read 4096 c) ((Err e) (Err e)) ((Ok b) (if (eq (bytes-length b) 0) (Ok acc) (read-all c (bytes-append acc b)))))))\n\
(def ok (fn (r) (match r ((Ok x) x) ((Err e) (panic (show e))))))\n";

fn assert_note(notes: &Value, builtin: &str, host: &str) {
    let n = &notes[0];
    assert_eq!(n["code"], "net.not_allowed", "{notes}");
    assert_eq!(
        n["message"],
        format!(
            "`{builtin}` was refused for `{host}`: MCP eval and debug sessions reach only loopback"
        ),
        "{notes}"
    );
    assert!(
        n["hint"]
            .as_str()
            .unwrap()
            .contains("alang serve --allow-net"),
        "{notes}"
    );
    assert_eq!(
        notes.as_array().unwrap().len(),
        1,
        "one note per run: {notes}"
    );
}

#[test]
fn loopback_works_without_a_note() {
    let f = fx(false);
    f.ok("define", json!({ "source": ECHO }));
    let r = f.eval(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (t (spawn s (fn () (echo-one l)))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (w (ok (tcp-write #x\"68656c6c6f\" c))) (h (ok (tcp-shutdown c)))) (read-all c #x\"\"))))",
    );
    assert_eq!(r["value"], "(Ok #x\"68656c6c6f\")", "{r}");
    assert!(r.get("notes").is_none(), "{r}");
    let r = f.eval("(net-resolve \"127.0.0.1\")");
    assert_eq!(r["value"], "(Ok (array \"127.0.0.1\"))", "{r}");
    assert!(r.get("notes").is_none(), "{r}");
}

#[test]
fn non_loopback_is_not_allowed_with_a_note() {
    let f = fx(false);
    let r = f.eval("(tcp-connect \"192.0.2.1\" 80)");
    assert_eq!(r["value"], "(Err (NotAllowed))", "{r}");
    assert_note(&r["notes"], "tcp-connect", "192.0.2.1");
    let r = f.eval("(tcp-listen \"0.0.0.0\" 0)");
    assert_eq!(r["value"], "(Err (NotAllowed))", "{r}");
    assert_note(&r["notes"], "tcp-listen", "0.0.0.0");
    let r = f.eval("(tcp-listen \"::\" 0)");
    assert_eq!(r["value"], "(Err (NotAllowed))", "{r}");
    let r = f.eval("(net-resolve \"192.0.2.1\")");
    assert_eq!(r["value"], "(Err (NotAllowed))", "{r}");
    assert_note(&r["notes"], "net-resolve", "192.0.2.1");
    // A resolution failure is still HostNotFound, with no note.
    let r = f.eval("(net-resolve \"no such host\")");
    assert_eq!(r["value"], "(Err (HostNotFound))", "{r}");
    assert!(r.get("notes").is_none(), "{r}");
    // Only the first refusal is noted.
    let r = f.eval("(Pair (tcp-connect \"192.0.2.1\" 80) (net-resolve \"192.0.2.2\"))");
    assert_eq!(
        r["value"], "(Pair (Err (NotAllowed)) (Err (NotAllowed)))",
        "{r}"
    );
    assert_note(&r["notes"], "tcp-connect", "192.0.2.1");
}

#[test]
fn a_faulted_eval_keeps_the_note_after_the_fault() {
    let f = fx(false);
    let ds = f
        .call(
            "eval",
            json!({ "expr": "(let ((r (tcp-connect \"192.0.2.1\" 80))) (panic \"x\"))" }),
        )
        .unwrap_err();
    let codes: Vec<&str> = ds.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["eval.panic", "net.not_allowed"], "{ds:#?}");
}

#[test]
fn allow_net_lifts_the_policy() {
    let f = fx(true);
    let r = f.eval("(tcp-listen \"0.0.0.0\" 0)");
    let v = r["value"].as_str().unwrap();
    assert!(
        v.starts_with("(Ok <listener 0.0.0.0:") && v.ends_with(">)"),
        "{r}"
    );
    assert!(r.get("notes").is_none(), "{r}");
}

#[test]
fn debug_sessions_reach_only_loopback() {
    let f = fx(false);
    let r = f.ok(
        "debug_start",
        json!({ "expr": "(tcp-listen \"0.0.0.0\" 0)" }),
    );
    assert!(r.get("notes").is_none(), "{r}");
    let id = r["session"].clone();
    let r = f.ok("debug_step", json!({ "session": id, "mode": "continue" }));
    assert_eq!(r["value"], "(Err (NotAllowed))", "{r}");
    assert_eq!(r["ended"], true, "{r}");
    assert_note(&r["notes"], "tcp-listen", "0.0.0.0");
}

#[test]
fn debug_sessions_with_allow_net_are_unrestricted() {
    let f = fx(true);
    let r = f.ok(
        "debug_start",
        json!({ "expr": "(tcp-listen \"0.0.0.0\" 0)" }),
    );
    let id = r["session"].clone();
    let r = f.ok("debug_step", json!({ "session": id, "mode": "continue" }));
    let v = r["value"].as_str().unwrap();
    assert!(v.starts_with("(Ok <listener 0.0.0.0:"), "{r}");
    assert!(r.get("notes").is_none(), "{r}");
}

/// The addresses in a shown `(Ok (array "a" "b" …))`.
fn addresses(v: &str) -> Vec<std::net::IpAddr> {
    let inner = v
        .strip_prefix("(Ok (array")
        .and_then(|s| s.strip_suffix("))"))
        .unwrap_or_else(|| panic!("not an address array: {v}"));
    inner
        .split('"')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| s.parse().unwrap_or_else(|e| panic!("{s}: {e}")))
        .collect()
}

#[test]
fn names_resolve_to_their_loopback_addresses() {
    let f = fx(false);
    let r = f.eval("(net-resolve \"localhost\")");
    let ips = addresses(r["value"].as_str().unwrap());
    assert!(!ips.is_empty(), "{r}");
    assert!(ips.iter().all(|ip| ip.is_loopback()), "{r}");
    assert!(r.get("notes").is_none(), "{r}");
    // An IPv4-mapped loopback address is loopback.
    let r = f.eval("(net-resolve \"::ffff:127.0.0.1\")");
    assert_eq!(r["value"], "(Ok (array \"::ffff:127.0.0.1\"))", "{r}");
    assert!(r.get("notes").is_none(), "{r}");
}

#[test]
fn connecting_by_name_reaches_a_loopback_listener() {
    let f = fx(false);
    f.ok("define", json!({ "source": ECHO }));
    let r = f.eval(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (t (spawn s (fn () (echo-one l)))) (c (ok (tcp-connect \"localhost\" (port-of l)))) (w (ok (tcp-write #x\"6869\" c))) (h (ok (tcp-shutdown c)))) (read-all c #x\"\"))))",
    );
    assert_eq!(r["value"], "(Ok #x\"6869\")", "{r}");
    assert!(r.get("notes").is_none(), "{r}");
}

#[test]
fn a_timed_out_eval_keeps_the_note_after_the_fault() {
    let f = fx(false);
    let ds = f
        .call(
            "eval",
            json!({
                "expr": "(let ((r (tcp-connect \"192.0.2.1\" 80))) (sleep 1000000))",
                "timeout_ms": 200,
                "clock": "real",
            }),
        )
        .unwrap_err();
    let codes: Vec<&str> = ds.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["eval.timeout", "net.not_allowed"], "{ds:#?}");
}

#[test]
fn a_debug_session_s_final_fault_carries_the_note() {
    let f = fx(false);
    let r = f.ok(
        "debug_start",
        json!({ "expr": "(let ((r (tcp-listen \"0.0.0.0\" 0))) (panic \"x\"))" }),
    );
    let id = r["session"].clone();
    let r = f.ok("debug_step", json!({ "session": id, "mode": "continue" }));
    assert_eq!(r["fault"]["code"], "eval.panic", "{r}");
    assert_eq!(r["final"], true, "{r}");
    assert_note(&r["notes"], "tcp-listen", "0.0.0.0");
}
