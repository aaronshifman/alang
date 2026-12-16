//! An end-to-end MCP session over stdio with the acceptance programs (spec §8): `alang serve`
//! speaks newline-delimited JSON-RPC 2.0; the agent defines programs A and B, evaluates, makes a
//! type-changing update, reads the todo list, searches by type, builds a native binary and runs
//! it, then closes stdin. The interaction log must hold one line per tool call.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

const ALANG: &str = env!("CARGO_BIN_EXE_alang");
/// How long to wait for any one reply (a build compiles with clang).
const TIMEOUT: Duration = Duration::from_secs(300);

fn interp_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../alang-interp")
}

fn corpus(name: &str) -> String {
    std::fs::read_to_string(interp_dir().join("tests/corpus").join(name)).unwrap()
}

/// The original `to-list` from words.alang.
const TO_LIST: &str = "(def to-list (fn (m acc)
  (match m
    ((Tip) acc)
    ((Bin l k v r) (to-list l (Cons (Pair k v) (to-list r acc)))))))";

/// `to-list` without the counts: its type becomes `(-> (Map k v) (List k) (List k))`, which
/// `main` (passing the result to `print-all`, which wants pairs) no longer checks against.
const KEYS_ONLY: &str = "(def to-list (fn (m acc)
  (match m
    ((Tip) acc)
    ((Bin l k v r) (to-list l (Cons k (to-list r acc)))))))";

struct Session {
    child: Child,
    stdin: Option<ChildStdin>,
    lines: mpsc::Receiver<String>,
    next_id: u64,
    calls: Vec<String>,
}

/// The server is killed and reaped before the test's scratch dir (declared earlier) goes, also
/// when an assert fails.
impl Drop for Session {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl Session {
    fn start(codebase: &Path) -> Session {
        let mut child = Command::new(ALANG)
            .args(["serve", "--codebase", codebase.to_str().unwrap()])
            // A generous check budget, so a slow machine never turns a verdict into `unchecked`.
            .env("ALANG_CHECK_TIME_MS", "60000")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .unwrap();
        let stdin = child.stdin.take();
        let stdout = child.stdout.take().unwrap();
        let (tx, lines) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                let Ok(line) = line else { break };
                if tx.send(line).is_err() {
                    break;
                }
            }
        });
        Session {
            child,
            stdin,
            lines,
            next_id: 1,
            calls: Vec::new(),
        }
    }

    fn send(&mut self, msg: &Value) {
        let stdin = self.stdin.as_mut().expect("stdin is open");
        writeln!(stdin, "{msg}").unwrap();
        stdin.flush().unwrap();
    }

    /// Sends a request and returns its `result`, skipping notifications and other replies.
    fn request(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        self.send(&json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }));
        let deadline = Instant::now() + TIMEOUT;
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            let line = self
                .lines
                .recv_timeout(left)
                .unwrap_or_else(|e| panic!("no reply to `{method}` (id {id}): {e}"));
            if line.trim().is_empty() {
                continue;
            }
            let msg: Value = serde_json::from_str(&line)
                .unwrap_or_else(|e| panic!("not JSON from the server: {e}: {line}"));
            if msg.get("id") != Some(&json!(id)) {
                // A notification (no id) or a request from the server: not our reply.
                continue;
            }
            if let Some(err) = msg.get("error") {
                panic!("`{method}` failed: {err}");
            }
            return msg["result"].clone();
        }
    }

    /// Calls a tool and returns its parsed `{"ok", "errors"}` body.
    fn call(&mut self, tool: &str, args: Value) -> Value {
        self.calls.push(tool.to_string());
        let r = self.request("tools/call", json!({ "name": tool, "arguments": args }));
        let text = r["content"][0]["text"]
            .as_str()
            .unwrap_or_else(|| panic!("`{tool}` reply has no text: {r}"));
        let body: Value = serde_json::from_str(text).unwrap();
        let errors = body["errors"].as_array().unwrap();
        assert_eq!(
            r["isError"].as_bool().unwrap_or(false),
            !errors.is_empty(),
            "`{tool}`: isError disagrees with the errors: {r}"
        );
        body
    }

    /// Calls a tool that must succeed and returns its `ok` value.
    fn ok(&mut self, tool: &str, args: Value) -> Value {
        let body = self.call(tool, args.clone());
        assert_eq!(body["errors"], json!([]), "`{tool}` {args} failed: {body}");
        body["ok"].clone()
    }
}

fn names(items: &Value) -> Vec<&str> {
    items
        .as_array()
        .unwrap()
        .iter()
        .map(|i| i["name"].as_str().unwrap())
        .collect()
}

#[test]
fn an_agent_session_over_stdio() {
    let tmp = tempfile::Builder::new()
        .prefix("alang-mcp-session-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
    let mut s = Session::start(&dir.join("app.alang"));

    // 1. initialize, then the initialized notification.
    let init = s.request(
        "initialize",
        json!({
            "protocolVersion": "2025-06-18",
            "capabilities": {},
            "clientInfo": { "name": "mcp-session-test", "version": "0" }
        }),
    );
    let version = init["protocolVersion"].as_str().unwrap();
    assert!(!version.is_empty());
    assert_eq!(init["serverInfo"]["name"], "alang");
    assert!(init["capabilities"]["tools"].is_object(), "{init}");
    assert!(init["instructions"].as_str().unwrap().contains("alang"));
    s.send(&json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }));

    // 2. tools/list has every tool.
    let list = s.request("tools/list", json!({}));
    let mut tools = names(&list["tools"]);
    tools.sort_unstable();
    let mut want = vec![
        "assumptions",
        "build",
        "check",
        "debug_break",
        "debug_breaks",
        "debug_drop",
        "debug_end",
        "debug_eval",
        "debug_fork",
        "debug_frames",
        "debug_redefine",
        "debug_rewind",
        "debug_snapshot",
        "debug_snapshots",
        "debug_start",
        "debug_step",
        "debug_unbreak",
        "debug_watch",
        "debug_unwatch",
        "define",
        "dependencies",
        "context",
        "dependents",
        "eval",
        "fill",
        "find",
        "history",
        "lib_install",
        "lib_remove",
        "lib_upgrade",
        "libs",
        "ls",
        "note_add",
        "note_delete",
        "note_edit",
        "notes",
        "patch",
        "rename",
        "rename_namespace",
        "todo",
        "typeof",
        "unassume",
        "update",
        "view",
    ];
    want.sort_unstable();
    assert_eq!(tools, want);

    // 3. define A, then B. Both define `main`, so A's is renamed out of the way first.
    let a = s.ok("define", json!({ "source": corpus("gadt.alang") }));
    assert_eq!(names(&a["items"]), ["Expr", "eval", "program", "main"]);
    assert_eq!(
        s.ok("rename", json!({ "old": "main", "new": "gadt-main" })),
        json!({})
    );
    let b = s.ok("define", json!({ "source": corpus("words.alang") }));
    assert!(names(&b["items"]).contains(&"to-list"));
    assert!(names(&b["items"]).contains(&"main"));

    // 4. eval against A.
    let v = s.ok(
        "eval",
        json!({ "expr": "(eval (If (BoolE true) (Lit 1) (Lit 2)))" }),
    );
    assert_eq!(v["value"], "1");
    assert_eq!(v["type"], "Int");

    // 5. A type-changing update of `to-list`: its only dependent is `main` (its self-reference
    // is not a dependency), which no longer checks and goes to todo, keeping its old version.
    let main_before = s.ok("view", json!({ "name": "main" }))["item"]["hash"].clone();
    // Over the wire too, results show short hashes, and a short hash is a name (A1 T9).
    let short = main_before.as_str().unwrap();
    assert!((8..64).contains(&short.len()), "{main_before}");
    assert_eq!(
        s.ok("view", json!({ "name": short }))["item"]["name"],
        "main"
    );
    let full = s.ok("view", json!({ "name": "main", "full_hashes": true }))["item"]["hash"].clone();
    assert!(full.as_str().unwrap().len() == 64 && full.as_str().unwrap().starts_with(short));
    let u = s.ok("update", json!({ "name": "to-list", "source": KEYS_ONLY }));
    assert_eq!(names(&u["moved"]), ["to-list"]);
    assert_eq!(names(&u["todo"]), ["main"]);
    let reason = u["todo"][0]["reason"].as_str().unwrap();
    assert!(reason.starts_with("type.mismatch"), "{reason}");
    let todo = s.ok("todo", json!({}));
    assert_eq!(names(&todo["items"]), ["main"]);
    assert_eq!(
        s.ok("view", json!({ "name": "main" }))["item"]["hash"],
        main_before
    );

    // 6. Back to the original: `main` checks again (against the same version it always used),
    // so it leaves todo without moving.
    let u = s.ok("update", json!({ "name": "to-list", "source": TO_LIST }));
    assert_eq!(names(&u["moved"]), ["to-list"]);
    assert_eq!(u["todo"], json!([]));
    assert_eq!(s.ok("todo", json!({}))["items"], json!([]));
    assert_eq!(
        s.ok("view", json!({ "name": "main" }))["item"]["hash"],
        main_before
    );

    // 7. find by type.
    let found = s.ok("find", json!({ "pattern": "(-> (Expr a) a)" }));
    assert!(names(&found["items"]).contains(&"eval"), "{found}");

    // 8. build B's main and run it.
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping the build step");
    } else {
        let out = dir.join("words");
        let built = s.ok(
            "build",
            json!({ "main": "main", "output": out.to_str().unwrap() }),
        );
        let binary = built["binary"].as_str().unwrap();
        assert_eq!(Path::new(binary), out);
        let run = Command::new(binary)
            .current_dir(interp_dir())
            .output()
            .unwrap();
        assert_eq!(run.status.code(), Some(0));
        assert_eq!(String::from_utf8_lossy(&run.stdout), corpus("words.out"));
    }

    // 9. Closing stdin ends the session; the server exits cleanly.
    drop(s.stdin.take());
    let deadline = Instant::now() + Duration::from_secs(30);
    let status = loop {
        if let Some(st) = s.child.try_wait().unwrap() {
            break st;
        }
        if Instant::now() > deadline {
            let _ = s.child.kill();
            panic!("the server did not exit after stdin closed");
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    assert_eq!(status.code(), Some(0));

    // 10. One log line per tool call, in order, with the tool's name.
    let log = std::fs::read_to_string(alang_mcp::log::path(&dir.join("app.alang"))).unwrap();
    let logged: Vec<String> = log
        .lines()
        .map(|l| {
            let v: Value = serde_json::from_str(l).unwrap();
            v["tool"].as_str().unwrap().to_string()
        })
        .collect();
    assert_eq!(logged, s.calls);
}

#[test]
fn a_spec_first_session() {
    let tmp = tempfile::Builder::new()
        .prefix("alang-mcp-spec-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
    let mut s = Session::start(&dir.join("app.alang"));
    s.request(
        "initialize",
        json!({
            "protocolVersion": "2025-06-18",
            "capabilities": {},
            "clientInfo": { "name": "mcp-spec-test", "version": "0" }
        }),
    );
    s.send(&json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }));

    s.ok(
        "define",
        json!({ "source": "(data (List a) (Nil) (Cons a (List a)))
(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
(def rev-ref (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (append (rev-ref r) (Cons x (Nil)))))))" }),
    );

    // 1. The spec comes first: unimplemented.
    let v = s.ok(
        "define",
        json!({ "source": "(spec rev : (forall (a) (-> (List a) (List a))) (prop matches (fn (xs) (eq (rev xs) (rev-ref xs)))))" }),
    );
    assert_eq!(v["checks"][0]["status"], "unimplemented", "{v}");

    // 2. A wrong implementation fails with a small counterexample, and goes to todo.
    let v = s.ok("define", json!({ "source": "(def rev (fn (xs) xs))" }));
    assert_eq!(v["checks"][0]["status"], "failed", "{v}");
    let ce = v["checks"][0]["counterexample"][0]
        .as_str()
        .unwrap()
        .to_string();
    assert_eq!(ce.matches("Cons").count(), 2, "{ce}");
    assert!(
        s.ok("todo", json!({}))["items"]
            .as_array()
            .unwrap()
            .iter()
            .any(|t| t["name"] == "rev")
    );

    // 3. Fixed: passes, todo is empty.
    let v = s.ok(
        "update",
        json!({ "name": "rev", "source": "(def rev (fn (xs) (rev-ref xs)))" }),
    );
    assert_eq!(v["checks"][0]["status"], "passed", "{v}");
    assert_eq!(s.ok("todo", json!({}))["items"], json!([]));

    // 4. A law over several definitions passes; breaking a helper (same type) fails it.
    let v = s.ok(
        "define",
        json!({ "source": "(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))
(law append-length (fn (xs ys) (eq (length (append xs ys)) (+ (length xs) (length ys)))))" }),
    );
    let law = v["checks"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["property"] == "append-length")
        .unwrap_or_else(|| panic!("{v}"));
    assert_eq!(law["status"], "passed", "{v}");
    let v = s.ok(
        "update",
        json!({ "name": "append", "source":
        "(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r (Nil)))))))" }),
    );
    let failed: Vec<&str> = v["checks"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|c| c["status"] == "failed")
        .map(|c| c["property"].as_str().unwrap())
        .collect();
    assert!(failed.contains(&"append-length"), "{v}");
    let summary = s.ok("check", json!({}))["summary"].clone();
    assert!(
        summary["failed"]
            .as_array()
            .unwrap()
            .iter()
            .any(|n| n == "append-length"),
        "{summary}"
    );

    // Closing stdin ends the session; the server exits cleanly.
    drop(s.stdin.take());
    let deadline = Instant::now() + Duration::from_secs(30);
    let status = loop {
        if let Some(st) = s.child.try_wait().unwrap() {
            break st;
        }
        if Instant::now() > deadline {
            let _ = s.child.kill();
            panic!("the server did not exit after stdin closed");
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    assert_eq!(status.code(), Some(0));
}

const LOCKED_SORT: &str = "(data (List a) (Nil) (Cons a (List a)))
(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))
(def insert (fn (x xs) (match xs ((Nil) (Cons x (Nil))) ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (insert x r)))))))
(def sort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (insert x (sort r))))))
(def sorted? (fn (xs) (match xs ((Nil) true) ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (<= x y) (sorted? r) false)))))))
(spec sort : (-> (List Int) (List Int)) (prop sorted (fn (xs) (sorted? (sort xs)))))";

fn cli(args: &[&str]) -> std::process::Output {
    Command::new(ALANG).args(args).output().unwrap()
}

#[test]
fn a_human_locks_and_the_agent_works_within_it() {
    let tmp = tempfile::Builder::new()
        .prefix("alang-mcp-lock-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
    let db = dir.join("app.alang");
    let dbs = db.to_str().unwrap();
    let src = dir.join("prog.alang");
    std::fs::write(&src, LOCKED_SORT).unwrap();

    // The human defines the program and approves the spec.
    let o = cli(&["define", "--codebase", dbs, src.to_str().unwrap()]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let o = cli(&["lock", "--codebase", dbs, "sort"]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    // The human's gate: the weak spec leaves a survivor, so adequacy exits 1.
    let o = Command::new(ALANG)
        .args(["check", "--codebase", dbs, "--adequacy", "sort"])
        .env("ALANG_CHECK_TIME_MS", "60000")
        .output()
        .unwrap();
    assert_eq!(
        o.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&o.stdout)
    );

    // The agent works over MCP within the lock.
    let mut s = Session::start(&db);
    s.request(
        "initialize",
        json!({
            "protocolVersion": "2025-06-18",
            "capabilities": {},
            "clientInfo": { "name": "mcp-lock-test", "version": "0" }
        }),
    );
    s.send(&json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }));

    let v = s.ok("view", json!({ "name": "sort" }));
    let locks = v.to_string();
    assert!(locks.contains("approved_source"), "{v}");
    assert!(locks.contains("\"state\":\"locked\""), "{v}");

    let v = s.ok("check", json!({ "name": "sort", "adequacy": true }));
    assert!(
        !v["adequacy"]["survived"].as_array().unwrap().is_empty(),
        "{v}"
    );

    // The agent may not weaken the locked property...
    let ty = "(-> (List Int) (List Int))";
    let weak = format!("(spec sort : {ty} (prop sorted (fn (xs) true)))");
    let b = s.call("update", json!({ "name": "sort", "source": weak }));
    assert_eq!(b["errors"][0]["code"], "spec.locked", "{b}");

    // ...but may strengthen it, which closes the gap.
    let strong = format!(
        "(spec sort : {ty} (prop sorted (fn (xs) (sorted? (sort xs)))) \
         (prop keeps (fn (xs) (eq (length (sort xs)) (length xs)))))"
    );
    let b = s.call("update", json!({ "name": "sort", "source": strong }));
    assert_eq!(b["errors"], json!([]), "{b}");
    let v = s.ok("check", json!({ "name": "sort", "adequacy": true }));
    assert!(
        v["adequacy"]["survived"].as_array().unwrap().is_empty(),
        "{v}"
    );

    // Weakening a helper drifts the locked property.
    let v = s.ok(
        "update",
        json!({ "name": "sorted?", "source":
        "(def sorted? (fn (xs) (match xs ((Nil) true) ((Cons x r) (<= x x)))))" }),
    );
    let drifted: Vec<&str> = v["checks"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|c| c["drifted"] == true)
        .map(|c| c["property"].as_str().unwrap())
        .collect();
    assert_eq!(drifted, ["sort/sorted"], "{v}");
    let v = s.ok("check", json!({ "name": "sort" }));
    assert_eq!(v["summary"]["drifted"], json!(["sort/sorted"]), "{v}");
    let v = s.ok("view", json!({ "name": "sort" }));
    assert!(v.to_string().contains("moved_helpers"), "{v}");

    drop(s.stdin.take());
    let status = s.child.wait().unwrap();
    assert_eq!(status.code(), Some(0));

    // The human sees the drift, and re-approving clears it.
    let o = cli(&["check", "--codebase", dbs, "sort"]);
    assert!(
        String::from_utf8_lossy(&o.stdout).contains("drifted"),
        "{}",
        String::from_utf8_lossy(&o.stdout)
    );
    assert!(cli(&["lock", "--codebase", dbs, "sort"]).status.success());
    let o = cli(&["check", "--codebase", dbs, "sort"]);
    assert!(!String::from_utf8_lossy(&o.stdout).contains("drifted"));
}

#[test]
fn a_library_is_installed_and_upgraded_in_a_session() {
    let tmp = tempfile::Builder::new()
        .prefix("alang-mcp-lib-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
    let db = dir.join("app.alang");

    // Build the two bundles with the CLI: v2 changes `area`'s type incompatibly.
    for (n, body) in [
        ("1", "(def area (fn (r) (*. r r)))"),
        ("2", "(def area (fn (r) (<. 0.0 r)))"),
    ] {
        let dev = dir.join(format!("dev{n}.db"));
        let devs = dev.to_str().unwrap();
        let src = dir.join(format!("geo{n}.alang"));
        std::fs::write(&src, format!("(namespace geo)\n{body}")).unwrap();
        let o = cli(&["define", "--codebase", devs, src.to_str().unwrap()]);
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        // Bundles sit beside the session's codebase (`pack` resolves against the cwd).
        let packed = dir.join(format!("geo{n}"));
        let bundle = packed.to_str().unwrap();
        let o = cli(&[
            "lib",
            "pack",
            "--codebase",
            devs,
            "geo",
            bundle,
            "--version",
            n,
        ]);
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        assert!(packed.exists(), "bundle {packed:?} missing");
    }

    let mut s = Session::start(&db);
    s.request(
        "initialize",
        json!({
            "protocolVersion": "2025-06-18",
            "capabilities": {},
            "clientInfo": { "name": "mcp-lib-test", "version": "0" }
        }),
    );
    s.send(&json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }));

    s.ok("lib_install", json!({ "bundle": "geo1" }));
    let libs = s.ok("libs", json!({})).to_string();
    assert!(libs.contains("lib.std"), "{libs}");
    assert!(libs.contains("lib.geo"), "{libs}");

    s.ok(
        "define",
        json!({ "source": "(use lib.geo)\n(def big (fn (r) (+. 1.0 (area r))))" }),
    );
    s.ok(
        "lib_upgrade",
        json!({ "mount": "lib.geo", "bundle": "geo2" }),
    );
    let todo = s.ok("todo", json!({}));
    let items = todo.as_array().cloned().unwrap_or_else(|| {
        todo["items"]
            .as_array()
            .cloned()
            .unwrap_or_else(|| panic!("{todo}"))
    });
    let big = items
        .iter()
        .find(|t| t["name"] == "big")
        .unwrap_or_else(|| panic!("no todo for big: {todo}"));
    assert!(
        big["reason"]
            .as_str()
            .unwrap()
            .starts_with("lib.upgraded: "),
        "{big}"
    );

    s.ok(
        "update",
        json!({ "name": "big", "source": "(use lib.geo)\n(def big (fn (r) (area r)))" }),
    );
    let todo = s.ok("todo", json!({}));
    let empty = todo.as_array().is_some_and(|a| a.is_empty())
        || todo["items"].as_array().is_some_and(|a| a.is_empty());
    assert!(empty, "{todo}");

    drop(s.stdin.take());
    assert_eq!(s.child.wait().unwrap().code(), Some(0));
}

#[test]
fn an_effects_session() {
    let tmp = tempfile::Builder::new()
        .prefix("alang-mcp-effects-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
    let mut s = Session::start(&dir.join("app.alang"));
    s.request(
        "initialize",
        json!({
            "protocolVersion": "2025-06-18",
            "capabilities": {},
            "clientInfo": { "name": "mcp-effects-test", "version": "0" }
        }),
    );
    s.send(&json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }));

    // 1. A list map, a printing function over it, and a countdown on Int.
    s.ok(
        "define",
        json!({ "source": "(data (List a) (Nil) (Cons a (List a)))
(def map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons (f x) (map f r))))))
(def shout (fn (xs) (map (fn (x) (println x)) xs)))
(def countdown (fn (n) (if (<= n 0) 0 (countdown (- n 1)))))" }),
    );

    // 2. Rows are inferred and printed: `map` is effect-polymorphic and total, `shout` has
    // println's row, and the countdown on Int is not structural, so it may diverge.
    let ty = |s: &mut Session, e: &str| s.ok("typeof", json!({ "expr": e }))["type"].clone();
    assert_eq!(
        ty(&mut s, "map"),
        "(forall (a b e) (-> (-> a (! e b)) (List a) (! e (List b))))"
    );
    assert_eq!(
        ty(&mut s, "shout"),
        "(-> (List String) (! [io exn] (List Unit)))"
    );
    assert_eq!(ty(&mut s, "countdown"), "(-> Int (! [div] Int))");

    // 3. An assumption removes `div`, and is listed.
    s.ok("define", json!({ "source": "(assume-total countdown)" }));
    assert_eq!(ty(&mut s, "countdown"), "(-> Int Int)");
    let listed = s.ok("assumptions", json!({})).to_string();
    assert!(listed.contains("countdown"), "{listed}");

    // 4. A law that prints is refused.
    let b = s.call(
        "define",
        json!({ "source": "(law loud (fn (x) (let ((u (println \"checking\"))) (eq x x))))" }),
    );
    let code = b["errors"][0]["code"].as_str().unwrap_or_default();
    assert!(code.starts_with("spec.effectful_property"), "{b}");

    // 5. Effects are erased: running is unchanged.
    let v = s.ok("eval", json!({ "expr": "(shout (Cons \"a\" (Nil)))" }));
    assert_eq!(v["stdout"], "a\n", "{v}");

    // 6. A debug session: paused at the start, a breakpoint, then on to the end.
    let r = s.ok("debug_start", json!({ "expr": "(countdown 2)" }));
    assert_eq!(r["location"]["at"], "in expr: (countdown 2)", "{r}");
    let id = r["session"].clone();
    // The session has its condition typed on the server's worker at the first hit.
    let b = s.ok(
        "debug_break",
        json!({ "path": "countdown", "when": "(< n 3)" }),
    );
    assert_eq!((&b["id"], &b["typing"]), (&json!(1), &json!("once")), "{b}");
    let r = s.ok("debug_step", json!({ "session": id, "mode": "continue" }));
    assert_eq!(r["breakpoint"], json!({ "id": 1 }), "{r}");
    assert!(
        r["location"]["at"]
            .as_str()
            .unwrap()
            .starts_with("in countdown: "),
        "{r}"
    );
    let fr = s.ok("debug_frames", json!({ "session": id }));
    assert_eq!(
        fr["tasks"][0]["frames"][0]["locals"],
        json!([{"name": "n", "value": "2"}]),
        "{fr}"
    );
    s.ok("debug_unbreak", json!({ "id": 1 }));
    let r = s.ok("debug_step", json!({ "session": id, "mode": "continue" }));
    assert_eq!(r["value"], "0", "{r}");
    assert_eq!(r["ended"], true, "{r}");
    let b = s.call("debug_step", json!({ "session": id, "mode": "step" }));
    assert_eq!(b["errors"][0]["code"], "debug.ended", "{b}");

    drop(s.stdin.take());
    assert_eq!(s.child.wait().unwrap().code(), Some(0));
}

/// Two spawned tasks print `a` and `b`; the seed picks their order (Task 6's `RACE`).
const RACE: &str = "(def two (fn (u) (scope (fn (s) (let ((a (spawn (fn () (print \"a\")) s))
                                                    (b (spawn (fn () (print \"b\")) s)))
                                                unit)))))";

impl Session {
    /// Sends a `tools/call` with an explicit id and does not wait for its reply.
    fn send_call(&mut self, id: u64, tool: &str, args: Value) {
        self.calls.push(tool.to_string());
        self.send(&json!({
            "jsonrpc": "2.0", "id": id, "method": "tools/call",
            "params": { "name": tool, "arguments": args }
        }));
    }

    /// Reads replies (messages with an id) until one with `id` arrives, returning every reply
    /// read, in arrival order.
    fn replies_until(&mut self, id: u64) -> Vec<Value> {
        let deadline = Instant::now() + TIMEOUT;
        let mut got = Vec::new();
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            let line = self
                .lines
                .recv_timeout(left)
                .unwrap_or_else(|e| panic!("no reply with id {id}: {e}; got {got:?}"));
            if let Some(msg) = reply(&line) {
                let done = msg["id"] == json!(id);
                got.push(msg);
                if done {
                    return got;
                }
            }
        }
    }

    /// Every reply that arrives within `wait`.
    fn replies_within(&mut self, wait: Duration) -> Vec<Value> {
        let deadline = Instant::now() + wait;
        let mut got = Vec::new();
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            match self.lines.recv_timeout(left) {
                Ok(line) => got.extend(reply(&line)),
                Err(mpsc::RecvTimeoutError::Timeout) => return got,
                Err(mpsc::RecvTimeoutError::Disconnected) => panic!("the server closed stdout"),
            }
        }
    }
}

/// A server message that answers a request (it has an id and a result or an error).
fn reply(line: &str) -> Option<Value> {
    if line.trim().is_empty() {
        return None;
    }
    let msg: Value = serde_json::from_str(line)
        .unwrap_or_else(|e| panic!("not JSON from the server: {e}: {line}"));
    (msg.get("id").is_some() && (msg.get("result").is_some() || msg.get("error").is_some()))
        .then_some(msg)
}

/// A tool reply's parsed `{"ok", "errors"}` body.
fn body(msg: &Value) -> Value {
    assert!(msg.get("error").is_none(), "a JSON-RPC error: {msg}");
    let text = msg["result"]["content"][0]["text"]
        .as_str()
        .unwrap_or_else(|| panic!("a reply with no text: {msg}"));
    serde_json::from_str(text).unwrap()
}

#[test]
fn pipelined_evals_snapshots_and_a_cancellation() {
    let tmp = tempfile::Builder::new()
        .prefix("alang-mcp-pool-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
    let mut s = Session::start(&dir.join("app.alang"));
    s.request(
        "initialize",
        json!({
            "protocolVersion": "2025-06-18",
            "capabilities": {},
            "clientInfo": { "name": "mcp-pool-test", "version": "0" }
        }),
    );
    s.send(&json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }));

    // 1. `x`, and the seed-dependent race.
    s.ok("define", json!({ "source": format!("(def x 1)\n{RACE}") }));

    // 2. A slow eval on the real clock, then (without waiting for it) an update and a view.
    // The pool runs the eval off the worker, so the worker answers the other two meanwhile.
    // rmcp hands each request to its own task, so requests sent back to back may reach the
    // worker in either order (`seq` records the order they did). The gaps make send order
    // likely, but under load it isn't guaranteed, so nothing below depends on it: each result
    // is checked against the order the log's `seq` says the three arrived in.
    let pipelined = s.calls.len();
    let gap = || std::thread::sleep(Duration::from_millis(300));
    s.send_call(
        10,
        "eval",
        json!({ "expr": "(let ((u (sleep 3000))) x)", "clock": "real", "timeout_ms": 60000 }),
    );
    gap();
    s.send_call(11, "update", json!({ "name": "x", "source": "(def x 2)" }));
    gap();
    s.send_call(12, "view", json!({ "name": "x" }));

    // 3. 11 and 12 answer before 10 (in either order: 10 sleeps 3 s of real time), and each
    // sees `x` as it was when it arrived.
    let got = s.replies_until(10);
    let mut ids: Vec<u64> = got.iter().map(|m| m["id"].as_u64().unwrap()).collect();
    assert_eq!(ids.pop(), Some(10), "{got:?}");
    ids.sort();
    assert_eq!(ids, [11, 12], "{got:?}");
    let by_id = |id: u64| body(got.iter().find(|m| m["id"] == json!(id)).unwrap());
    assert_eq!(by_id(11)["errors"], json!([]), "{got:?}");
    // Each call is logged before its reply is sent, so the three are in the log by now.
    let log = std::fs::read_to_string(alang_mcp::log::path(&dir.join("app.alang"))).unwrap();
    let seq = |tool: &str| -> u64 {
        log.lines()
            .map(|l| serde_json::from_str::<Value>(l).unwrap())
            .find(|l| l["tool"] == tool)
            .unwrap_or_else(|| panic!("no {tool} in {log}"))["seq"]
            .as_u64()
            .unwrap()
    };
    let updated = seq("update");
    let x_then = |seq: u64| if seq > updated { "2" } else { "1" };
    let view = by_id(12);
    assert_eq!(view["errors"], json!([]), "{view}");
    assert_eq!(
        view["ok"]["source"],
        format!("(def x {})", x_then(seq("view"))),
        "{view} {log}"
    );
    let slow = by_id(10);
    assert_eq!(slow["errors"], json!([]), "{slow}");
    assert_eq!(slow["ok"]["value"], x_then(seq("eval")), "{slow} {log}");
    s.next_id = 100;
    assert_eq!(s.ok("eval", json!({ "expr": "x" }))["value"], "2");

    // 4. A cancelled eval: rmcp never answers it, and the session carries on.
    s.send_call(
        20,
        "eval",
        json!({ "expr": "(sleep 60000)", "clock": "real", "timeout_ms": 60000 }),
    );
    std::thread::sleep(Duration::from_millis(300));
    s.send(&json!({
        "jsonrpc": "2.0", "method": "notifications/cancelled",
        "params": { "requestId": 20, "reason": "the test changed its mind" }
    }));
    s.send_call(21, "eval", json!({ "expr": "(+ 1 1)" }));
    let mut got = s.replies_until(21);
    assert_eq!(body(got.last().unwrap())["ok"]["value"], "2", "{got:?}");
    got.extend(s.replies_within(Duration::from_secs(1)));
    assert!(
        got.iter().all(|m| m["id"] != json!(20)),
        "the cancelled eval was answered: {got:?}"
    );

    // 5. The same seed, the same interleaving.
    let race = |s: &mut Session| s.ok("eval", json!({ "expr": "(two unit)", "seed": 3 }));
    let first = race(&mut s);
    let second = race(&mut s);
    assert_eq!(first["stdout"], second["stdout"], "{first} {second}");
    assert_eq!(first["seed"], "3", "{first}");

    // 6. Closing stdin ends the session.
    drop(s.stdin.take());
    let deadline = Instant::now() + Duration::from_secs(60);
    let status = loop {
        if let Some(st) = s.child.try_wait().unwrap() {
            break st;
        }
        if Instant::now() > deadline {
            let _ = s.child.kill();
            panic!("the server did not exit after stdin closed");
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    assert_eq!(status.code(), Some(0));

    // One line per call, the cancelled eval included; by `seq`, the calls in send order (but
    // for the three pipelined ones, in the order they arrived).
    let log = std::fs::read_to_string(alang_mcp::log::path(&dir.join("app.alang"))).unwrap();
    let mut lines: Vec<Value> = log
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines.len(), s.calls.len(), "{log}");
    let cancelled: Vec<&Value> = lines
        .iter()
        .filter(|l| l["errors"] == json!(["eval.cancelled"]))
        .collect();
    assert_eq!(cancelled.len(), 1, "{log}");
    assert_eq!(cancelled[0]["tool"], "eval", "{log}");
    lines.sort_by_key(|l| l["seq"].as_u64().unwrap_or_else(|| panic!("no seq: {l}")));
    let mut tools: Vec<&str> = lines.iter().map(|l| l["tool"].as_str().unwrap()).collect();
    let mut calls: Vec<&str> = s.calls.iter().map(String::as_str).collect();
    tools[pipelined..pipelined + 3].sort();
    calls[pipelined..pipelined + 3].sort();
    assert_eq!(tools, calls, "{log}");
}

const STATE: &str = "(effect (State s) (get : (-> s)) (put : (-> s Unit)))";

/// `run s thunk` runs `thunk` with the state starting at `s`, returning its result.
const RUN: &str = "(def run (fn (s0 thunk)
  ((handle (thunk)
     (get (k) (fn (s) ((k s) s)))
     (put (v k) (fn (s) ((k unit) v)))
     (return (x) (fn (s) x)))
   s0)))";

/// An agent defines an effect and a handler, runs it, meets `type.unhandled_effect` where a
/// user effect is left, and changes the effect to see the handler go to `todo` (spec §5).
#[test]
fn a_handlers_session() {
    let tmp = tempfile::Builder::new()
        .prefix("alang-mcp-handlers-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
    let mut s = Session::start(&dir.join("app.alang"));
    s.request(
        "initialize",
        json!({
            "protocolVersion": "2025-06-18",
            "capabilities": {},
            "clientInfo": { "name": "mcp-handlers-test", "version": "0" }
        }),
    );
    s.send(&json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }));
    let first_code = |b: &Value| {
        b["errors"][0]["code"]
            .as_str()
            .unwrap_or_default()
            .to_string()
    };

    // 1. The effect, a handler, and a counter that performs it.
    let d = s.ok(
        "define",
        json!({ "source": format!("{STATE}\n{RUN}\n(def incr (fn () (put (+ (get) 1))))") }),
    );
    assert_eq!(names(&d["items"]), ["State", "run", "incr"], "{d}");

    // 2. Handled, it runs.
    let v = s.ok(
        "eval",
        json!({ "expr": "(run 1 (fn () (let ((u (incr))) (get))))" }),
    );
    assert_eq!(v["value"], "2", "{v}");
    assert_eq!(v["type"], "Int", "{v}");

    // 3. Unhandled, it is refused before it runs, with a hint to wrap it in `handle`.
    let b = s.call("eval", json!({ "expr": "(get)" }));
    assert_eq!(first_code(&b), "type.unhandled_effect", "{b}");
    let hint = b["errors"][0]["hint"].as_str().unwrap_or_default();
    assert!(hint.contains("handle"), "{b}");
    let b = s.call("debug_start", json!({ "expr": "(get)" }));
    assert_eq!(first_code(&b), "type.unhandled_effect", "{b}");

    // 4. A `main` that performs is refused by build (before any compiling).
    s.ok(
        "define",
        json!({ "source": "(def main (fn () (println (show (+ 1 (get))))))" }),
    );
    let out = dir.join("main");
    let b = s.call(
        "build",
        json!({ "main": "main", "output": out.to_str().unwrap() }),
    );
    assert_eq!(first_code(&b), "type.unhandled_effect", "{b}");
    assert!(!out.exists());

    // 5. The effect as stored: its declaration, and its line in `ls`.
    let v = s.ok("view", json!({ "name": "State" }));
    assert_eq!(v["source"], STATE, "{v}");
    assert_eq!(v["item"]["kind"], "effect", "{v}");
    let ls = s.ok("ls", json!({}));
    let state = ls["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|i| i["name"] == "State")
        .unwrap_or_else(|| panic!("no State in {ls}"));
    assert_eq!(state["type"], "effect (State s)", "{ls}");

    // 6. A third operation: the handler no longer covers the effect and goes to todo, naming it.
    let u = s.ok(
        "update",
        json!({
            "name": "State",
            "source": "(effect (State s) (get : (-> s)) (put : (-> s Unit)) (reset : (-> Unit)))"
        }),
    );
    let run = u["todo"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["name"] == "run")
        .unwrap_or_else(|| panic!("run is not in todo: {u}"));
    let reason = run["reason"].as_str().unwrap();
    assert!(reason.contains("type.handler_ops"), "{reason}");
    assert!(reason.contains("reset"), "{reason}");
    let todo = s.ok("todo", json!({}));
    assert!(names(&todo["items"]).contains(&"run"), "{todo}");

    drop(s.stdin.take());
    assert_eq!(s.child.wait().unwrap().code(), Some(0));
}

/// A typed-hole lifecycle (TH1): a spec and a holed implementation go to todo with the hole's
/// report; checks skip it, eval faults at it, build refuses it; filling it with the top
/// candidate clears todo, the property passes and the build gets past the refusal.
#[test]
fn a_typed_holes_session() {
    let tmp = tempfile::Builder::new()
        .prefix("alang-mcp-holes-")
        .tempdir()
        .unwrap();
    let dir = tmp.path();
    let mut s = Session::start(&dir.join("app.alang"));
    s.request(
        "initialize",
        json!({
            "protocolVersion": "2025-06-18",
            "capabilities": {},
            "clientInfo": { "name": "mcp-holes-test", "version": "0" }
        }),
    );
    s.send(&json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }));
    let first_code = |b: &Value| {
        b["errors"][0]["code"]
            .as_str()
            .unwrap_or_default()
            .to_string()
    };

    // 1. A spec, then an implementation with a hole and a `main` that uses it. The holed
    // definition is in todo with its report; `main` is there for depending on it.
    s.ok(
        "define",
        json!({ "source": "(spec double : (-> Int Int) (prop twice (fn (x) (eq (double x) (+ x x)))))" }),
    );
    let d = s.ok(
        "define",
        json!({ "source": "(def double (fn (x) (+ x ?)))\n\
                           (def main (fn () (println (show (double 21)))))" }),
    );
    assert_eq!(names(&d["items"]), ["double", "main"], "{d}");
    let entry = |todo: &Value, name: &str| {
        todo.as_array()
            .unwrap()
            .iter()
            .find(|t| t["name"] == name)
            .unwrap_or_else(|| panic!("{name} is not in todo: {todo}"))
            .clone()
    };
    let double = entry(&d["todo"], "double");
    assert!(
        double["reason"].as_str().unwrap().starts_with("type.hole"),
        "{d}"
    );
    assert_eq!(double["holes"][0]["label"], "?1", "{d}");
    let main = entry(&d["todo"], "main");
    assert!(
        main["reason"]
            .as_str()
            .unwrap()
            .starts_with("type.hole_dependency"),
        "{d}"
    );

    // 2. `todo` shows the hole: its type, the local in scope and the candidates.
    let todo = s.ok("todo", json!({}));
    let mut listed = names(&todo["items"]);
    listed.sort_unstable();
    assert_eq!(listed, ["double", "main"], "{todo}");
    let h = entry(&todo["items"], "double")["holes"][0].clone();
    assert_eq!(h["label"], "?1", "{todo}");
    assert_eq!(h["expected"], "Int", "{todo}");
    assert_eq!(
        h["locals"][0],
        json!({ "name": "x", "type": "Int" }),
        "{todo}"
    );
    let top = h["candidates"][0].as_str().unwrap().to_string();
    assert_eq!(top, "x", "{todo}");

    // 3. The spec's property is not run over code with holes.
    let v = s.ok("check", json!({}));
    assert_eq!(v["summary"]["passed"], 0, "{v}");
    let twice = v["checks"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["property"].as_str().unwrap().contains("twice"))
        .unwrap_or_else(|| panic!("no twice in {v}"))
        .clone();
    assert_eq!(twice["status"], "unchecked", "{v}");
    assert_eq!(twice["fault"], "has holes", "{v}");

    // 4. Evaluating it reaches the hole: `eval.hole`, at the hole's path.
    let b = s.call("eval", json!({ "expr": "(double 21)" }));
    assert_eq!(first_code(&b), "eval.hole", "{b}");
    assert!(
        b["errors"][0]["message"].as_str().unwrap().contains("?1"),
        "{b}"
    );
    assert_eq!(b["errors"][0]["path"], "double/body/fn-body/arg[1]", "{b}");

    // 5. Build refuses before compiling anything.
    let out = dir.join("double");
    let build = json!({ "main": "main", "output": out.to_str().unwrap() });
    let b = s.call("build", build.clone());
    assert_eq!(first_code(&b), "build.has_holes", "{b}");
    assert!(
        b["errors"][0]["message"]
            .as_str()
            .unwrap()
            .contains("double (?1)"),
        "{b}"
    );
    assert!(!out.exists());

    // 6. Fill the hole with the top candidate: it replies as `update` does.
    let f = s.ok(
        "fill",
        json!({ "name": "double", "hole": "1", "source": top }),
    );
    // `main` moves with it, onto the filled version; the fill re-runs the property.
    assert_eq!(names(&f["moved"]), ["double", "main"], "{f}");
    assert_eq!(f["checks"][0]["property"], "double/twice", "{f}");
    assert_eq!(f["checks"][0]["status"], "passed", "{f}");
    assert_eq!(f["todo"], json!([]), "{f}");
    assert_eq!(
        s.ok("view", json!({ "name": "double" }))["source"],
        "(def double (fn (x) (+ x x)))"
    );

    // 7. Nothing is left in todo.
    assert_eq!(s.ok("todo", json!({}))["items"], json!([]));

    // 8. The property now runs, and passes.
    let v = s.ok("check", json!({}));
    assert_eq!(v["summary"]["passed"], 1, "{v}");
    assert_eq!(v["summary"]["unchecked"], json!([]), "{v}");
    let e = s.ok("eval", json!({ "expr": "(double 21)" }));
    assert_eq!(e["value"], "42", "{e}");

    // 9. Build gets past the refusal: it builds, or only lacks clang.
    let b = s.call("build", build);
    if b["errors"] == json!([]) {
        let binary = b["ok"]["binary"].as_str().unwrap();
        let run = Command::new(binary).output().unwrap();
        assert_eq!(run.status.code(), Some(0));
        assert_eq!(String::from_utf8_lossy(&run.stdout), "42\n");
    } else {
        assert_eq!(first_code(&b), "build.no_clang", "{b}");
    }

    drop(s.stdin.take());
    assert_eq!(s.child.wait().unwrap().code(), Some(0));
}
