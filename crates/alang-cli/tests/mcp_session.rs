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
    let dir = std::env::temp_dir().join(format!("alang-mcp-session-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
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

    // 2. tools/list has all 18 tools.
    let list = s.request("tools/list", json!({}));
    let mut tools = names(&list["tools"]);
    tools.sort_unstable();
    let mut want = vec![
        "build",
        "check",
        "define",
        "dependencies",
        "dependents",
        "eval",
        "find",
        "history",
        "ls",
        "note_add",
        "note_delete",
        "note_edit",
        "notes",
        "rename",
        "todo",
        "typeof",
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
    let log = std::fs::read_to_string(dir.join("interactions.jsonl")).unwrap();
    let logged: Vec<String> = log
        .lines()
        .map(|l| {
            let v: Value = serde_json::from_str(l).unwrap();
            v["tool"].as_str().unwrap().to_string()
        })
        .collect();
    assert_eq!(logged, s.calls);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_spec_first_session() {
    let dir = std::env::temp_dir().join(format!("alang-mcp-spec-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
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
    let _ = std::fs::remove_dir_all(&dir);
}
