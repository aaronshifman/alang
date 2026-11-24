#![allow(clippy::result_large_err)]

use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use alang_mcp::{Reply, Worker, tools};
use serde_json::{Value, json};

static N: AtomicUsize = AtomicUsize::new(0);

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))";
const LENGTH: &str = "(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))";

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

fn fx() -> Fx {
    let dir = std::env::temp_dir().join(format!(
        "alang-mcp-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let w = Worker::open(dir.join("code.db")).unwrap();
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

    fn err(&self, tool: &str, input: Value) -> String {
        match self.call(tool, input) {
            Ok(v) => panic!("{tool}: expected an error, got {v}"),
            Err(ds) => ds[0].code.clone(),
        }
    }

    fn log_lines(&self) -> Vec<Value> {
        let text = std::fs::read_to_string(self.dir.join("interactions.jsonl")).unwrap();
        text.lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect()
    }
}

fn names(items: &Value) -> Vec<String> {
    items
        .as_array()
        .unwrap()
        .iter()
        .map(|i| i["name"].as_str().unwrap().to_string())
        .collect()
}

fn is_hex64(v: &Value) -> bool {
    v.as_str()
        .is_some_and(|s| s.len() == 64 && s.chars().all(|c| c.is_ascii_hexdigit()))
}

#[test]
fn define_returns_items_with_types() {
    let f = fx();
    let r = f.ok("define", json!({"source": format!("{LIST}\n{LENGTH}")}));
    let items = r["items"].as_array().unwrap();
    assert_eq!(items.len(), 2);
    assert_eq!(items[0]["kind"], "data");
    assert_eq!(items[0]["name"], "List");
    assert_eq!(items[0]["type"], "(List a)");
    assert_eq!(items[0]["index"], 0);
    assert!(is_hex64(&items[0]["hash"]), "{}", items[0]["hash"]);
    assert_eq!(items[1]["kind"], "term");
    assert_eq!(items[1]["name"], "length");
    assert_eq!(items[1]["type"], "(forall (a) (-> (List a) Int))");
    assert_eq!(
        f.err("define", json!({"source": "(def length 1)"})),
        "store.name_exists"
    );
}

#[test]
fn update_reports_moves_and_todo() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def one 1)\n(def two (+ one 1))"}),
    );
    let old_one = f.ok("view", json!({"name": "one"}))["item"]["hash"].clone();
    let r = f.ok(
        "update",
        json!({"name": "one", "source": "(def one \"s\")"}),
    );
    let moved = r["moved"].as_array().unwrap();
    assert_eq!(moved.len(), 1, "{r}");
    assert_eq!(moved[0]["kind"], "term");
    assert_eq!(moved[0]["name"], "one");
    assert_eq!(moved[0]["old"], old_one);
    assert!(is_hex64(&moved[0]["new"]));
    assert_ne!(moved[0]["new"], old_one);
    let todo = r["todo"].as_array().unwrap();
    assert_eq!(todo.len(), 1, "{r}");
    assert_eq!(todo[0]["kind"], "term");
    assert_eq!(todo[0]["name"], "two");
    assert!(
        todo[0]["reason"]
            .as_str()
            .unwrap()
            .starts_with("type.mismatch"),
        "{r}"
    );
    let t = f.ok("todo", json!({}));
    assert_eq!(names(&t["items"]), ["two"]);
    // A name that is not defined cannot be updated.
    assert_eq!(
        f.err("update", json!({"name": "nope", "source": "(def nope 1)"})),
        "store.not_found"
    );
}

#[test]
fn eval_reports_stderr_only_when_written() {
    let f = fx();
    let r = f.ok("eval", json!({"expr": "(let ((u (eprintln \"bad\"))) 1)"}));
    assert_eq!(r["stderr"], "bad\n");
    let r = f.ok("eval", json!({"expr": "1"}));
    assert!(r.get("stderr").is_none(), "{r}");
}

#[test]
fn eval_returns_value_type_and_output() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def inc (fn (x) (+ x 1)))\n(def spin (fn (n) (spin n)))"}),
    );
    let r = f.ok(
        "eval",
        json!({"expr": "(let ((u (println \"hi\"))) (inc 41))"}),
    );
    assert_eq!(r, json!({"value": "42", "type": "Int", "stdout": "hi\n"}));
    assert_eq!(
        f.err("eval", json!({"expr": "(spin 0)", "max_steps": 1000})),
        "eval.budget_exceeded"
    );
    assert_eq!(
        f.err(
            "eval",
            json!({"expr": "(spin 0)", "timeout_ms": 50, "max_steps": u64::MAX})
        ),
        "eval.timeout"
    );
    let r = f.ok("eval", json!({"expr": "(exit 3)"}));
    assert_eq!(r["exit_code"], 3);
    assert!(r.get("value").is_none(), "{r}");
    assert!(r["type"].is_string());
    assert_eq!(r["stdout"], "");
}

#[test]
fn typeof_checks_without_running() {
    let f = fx();
    let r = f.ok("typeof", json!({"expr": "(fn (x) x)"}));
    assert_eq!(r, json!({"type": "(forall (a) (-> a a))"}));
    // Not run: printing and exiting leave no trace.
    let r = f.ok("typeof", json!({"expr": "(exit 3)"}));
    assert!(r["type"].is_string());
    assert_eq!(
        f.err("typeof", json!({"expr": "(+ 1 \"x\")"})),
        "type.mismatch"
    );
}

#[test]
fn queries() {
    let f = fx();
    f.ok("define", json!({"source": format!("{LIST}\n{LENGTH}")}));
    f.ok(
        "define",
        json!({"source": "(def inc (fn (x) (+ x 1)))\n(def dec (fn (x) (- x 1)))\n(def g (+ (inc 1) 1))"}),
    );
    let v = f.ok("view", json!({"name": "length"}));
    assert_eq!(v["source"], LENGTH);
    assert_eq!(v["item"]["name"], "length");
    assert_eq!(v["item"]["type"], "(forall (a) (-> (List a) Int))");

    // An old version, by its display name.
    let old = f.ok("view", json!({"name": "inc"}))["item"]["hash"]
        .as_str()
        .unwrap()
        .to_string();
    f.ok(
        "update",
        json!({"name": "inc", "source": "(def inc (fn (x) (+ 1 x)))"}),
    );
    let display = format!("inc#{}", &old[..8]);
    let v = f.ok("view", json!({"name": display}));
    assert_eq!(v["source"], "(def inc (fn (x) (+ x 1)))");
    assert_eq!(v["item"]["name"], display);
    assert_eq!(v["item"]["hash"], old);
    // And by its full hash.
    assert_eq!(f.ok("view", json!({"name": old}))["item"]["hash"], old);
    assert_eq!(f.err("view", json!({"name": "nope"})), "store.not_found");

    assert_eq!(
        names(&f.ok("dependents", json!({"name": "List"}))["items"]),
        ["length"]
    );
    assert_eq!(
        names(&f.ok("dependencies", json!({"name": "length"}))["items"]),
        ["List"]
    );
    assert_eq!(
        names(&f.ok("find", json!({"pattern": "(-> Int Int)"}))["items"]),
        ["dec", "inc"]
    );
    assert_eq!(
        f.err("find", json!({"pattern": "(-> Strng Int)"})),
        "resolve.unknown_type"
    );
    assert_eq!(
        names(&f.ok("ls", json!({"prefix": "de"}))["items"]),
        ["dec"]
    );
    assert_eq!(
        names(&f.ok("ls", json!({}))["items"]),
        ["List", "dec", "g", "inc", "length"]
    );

    let h = f.ok("history", json!({"name": "inc"}));
    let entries = h["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 2, "{h}");
    assert_eq!(entries[0]["kind"], "term");
    assert_eq!(entries[0]["name"], "inc");
    assert_eq!(entries[0]["old"], Value::Null);
    assert_eq!(entries[0]["new"], old);
    assert_eq!(entries[0]["cause"], "define");
    assert_eq!(entries[1]["old"], old);
    assert!(is_hex64(&entries[1]["new"]));
    assert_eq!(entries[1]["cause"], "update");
}

#[test]
fn rename_terms_and_types() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": format!("{LIST}\n{LENGTH}\n(def one 1)")}),
    );
    assert_eq!(
        f.ok("rename", json!({"old": "one", "new": "uno"})),
        json!({})
    );
    assert_eq!(
        names(&f.ok("ls", json!({"prefix": "uno"}))["items"]),
        ["uno"]
    );
    assert_eq!(
        f.ok("rename", json!({"old": "List", "new": "Seq"})),
        json!({})
    );
    assert_eq!(
        f.ok("view", json!({"name": "length"}))["item"]["type"],
        "(forall (a) (-> (Seq a) Int))"
    );
    assert_eq!(
        f.err("rename", json!({"old": "uno", "new": "length"})),
        "store.name_exists"
    );
    assert_eq!(
        f.err("rename", json!({"old": "uno", "new": "Uno"})),
        "store.invalid_name"
    );
    assert_eq!(
        f.err("rename", json!({"old": "zero", "new": "nil"})),
        "store.not_found"
    );
    assert_eq!(
        f.err("rename", json!({"old": "Nope", "new": "Other"})),
        "store.not_found"
    );
}

#[test]
fn build_runs_natively() {
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping build test");
        return;
    }
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def main (fn () (println \"hello from alang\")))"}),
    );
    let r = f.ok("build", json!({"main": "main", "output": "prog"}));
    let binary = PathBuf::from(r["binary"].as_str().unwrap());
    assert!(binary.is_absolute(), "{}", binary.display());
    assert_eq!(binary, std::path::absolute(f.dir.join("prog")).unwrap());
    let o = std::process::Command::new(&binary).output().unwrap();
    assert!(o.status.success());
    assert_eq!(String::from_utf8_lossy(&o.stdout), "hello from alang\n");
    f.ok("define", json!({"source": "(def bad (fn (x) (+ x 1)))"}));
    assert_eq!(
        f.err("build", json!({"main": "bad", "output": "bad"})),
        "build.main_type"
    );
}

#[test]
fn a_panic_becomes_internal_and_the_worker_survives() {
    let f = fx();
    let r = f.w.call_blocking(|_| panic!("boom"));
    let ds = r.unwrap_err();
    assert_eq!(ds[0].code, "internal");
    assert!(ds[0].message.contains("boom"), "{}", ds[0].message);
    assert_eq!(f.ok("todo", json!({})), json!({"items": []}));
}

#[test]
fn bad_input_and_unknown_tools() {
    let f = fx();
    assert_eq!(f.err("define", json!({})), "mcp.bad_params");
    assert_eq!(f.err("define", json!({"source": 3})), "mcp.bad_params");
    assert_eq!(f.err("frobnicate", json!({})), "mcp.unknown_tool");
    // A tool that takes no parameters accepts a missing argument object.
    assert_eq!(f.ok("todo", Value::Null), json!({"items": []}));
}

#[test]
fn every_dispatch_is_logged() {
    let f = fx();
    let calls: Vec<(&str, Value, Option<&str>)> = vec![
        ("define", json!({"source": "(def one 1)"}), None),
        (
            "define",
            json!({"source": "(def one 2)"}),
            Some("store.name_exists"),
        ),
        ("eval", json!({"expr": "(+ one 1)"}), None),
        ("define", json!({}), Some("mcp.bad_params")),
        ("nope", json!({}), Some("mcp.unknown_tool")),
        ("todo", json!({}), None),
    ];
    for (tool, input, _) in &calls {
        let _ = f.call(tool, input.clone());
    }
    let lines = f.log_lines();
    assert_eq!(lines.len(), calls.len());
    for (line, (tool, input, err)) in lines.iter().zip(&calls) {
        assert_eq!(line["tool"], *tool);
        assert_eq!(&line["input"], input);
        assert!(line["ts"].as_u64().unwrap() > 1_700_000_000_000, "{line}");
        assert!(line["duration_ms"].is_u64(), "{line}");
        match err {
            None => {
                assert_eq!(line["errors"], json!([]), "{line}");
                assert!(line["result"].is_object(), "{line}");
            }
            Some(code) => {
                assert_eq!(line["errors"], json!([code]), "{line}");
                assert_eq!(line["result"], Value::Null, "{line}");
            }
        }
    }
    assert_eq!(lines[2]["result"]["value"], "2");
}

#[test]
fn parameter_docs_become_schema_descriptions() {
    let s = serde_json::to_value(rmcp::schemars::schema_for!(tools::EvalParams)).unwrap();
    let props = &s["properties"];
    for field in ["expr", "max_steps", "timeout_ms"] {
        assert!(props[field]["description"].is_string(), "{field}: {s}");
    }
    assert_eq!(s["required"], json!(["expr"]));
}

#[test]
fn oversized_source_is_refused() {
    let f = fx();
    let big = format!("(def big \"{}\")", "x".repeat(1 << 20));
    assert_eq!(f.err("define", json!({ "source": big })), "mcp.too_large");
    f.ok("define", json!({"source": "(def one 1)"}));
    assert_eq!(
        f.err("update", json!({ "name": "one", "source": big })),
        "mcp.too_large"
    );
    let expr = format!("\"{}\"", "x".repeat(1 << 20));
    assert_eq!(f.err("eval", json!({ "expr": expr })), "mcp.too_large");
    assert_eq!(f.err("typeof", json!({ "expr": expr })), "mcp.too_large");
    // Just under the cap is fine.
    let expr = format!("(string-length \"{}\")", "x".repeat((1 << 20) - 100));
    assert_eq!(f.ok("eval", json!({ "expr": expr }))["value"], "1048476");
}

#[test]
fn large_results_are_truncated_in_the_log() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def rep (fn (s n) (if (eq n 0) unit (let ((u (print s))) (rep s (- n 1))))))"}),
    );
    // 2 MiB of output: the reply keeps 1 MiB and a marker; the log keeps only the size.
    let r = f.ok("eval", json!({"expr": "(rep \"0123456789abcdef\" 131072)"}));
    let out = r["stdout"].as_str().unwrap();
    assert!(
        out.ends_with("\n…[output truncated: 1048576 more bytes]"),
        "{}",
        &out[out.len() - 60..]
    );
    assert_eq!(
        out.len(),
        (1 << 20) + "\n…[output truncated: 1048576 more bytes]".len()
    );
    let text = std::fs::read_to_string(f.dir.join("interactions.jsonl")).unwrap();
    let line = text.lines().last().unwrap();
    assert!(line.len() < 1000, "{} bytes", line.len());
    let v: Value = serde_json::from_str(line).unwrap();
    let len = v["result"]["truncated"].as_u64().unwrap();
    assert!(len > 64 * 1024, "{v}");
    // Small results are logged whole.
    f.ok("eval", json!({"expr": "1"}));
    assert_eq!(f.log_lines().last().unwrap()["result"]["value"], "1");
}

#[test]
fn build_refuses_outputs_that_would_clobber_the_codebase() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def main (fn () (println \"hi\")))"}),
    );
    std::fs::create_dir_all(f.dir.join("sub")).unwrap();
    let abs_db = f.dir.join("code.db").to_string_lossy().into_owned();
    for out in [
        "",
        "code.db",
        "./code.db",
        "sub/../code.db",
        abs_db.as_str(),
        "code.db-wal",
        "code.db-shm",
        "code.db-journal",
        "interactions.jsonl",
        "sub",
        ".",
    ] {
        assert_eq!(
            f.err("build", json!({"main": "main", "output": out})),
            "build.bad_output",
            "{out:?}"
        );
    }
    // The codebase still works.
    assert_eq!(f.ok("eval", json!({"expr": "(+ 1 1)"}))["value"], "2");
}

#[test]
fn history_of_an_unknown_name_is_not_found() {
    let f = fx();
    assert_eq!(
        f.err("history", json!({"name": "nothing"})),
        "store.not_found"
    );
    f.ok("define", json!({"source": "(def one 1)"}));
    let h = f.ok("history", json!({"name": "one"}));
    assert_eq!(h["entries"].as_array().unwrap().len(), 1);
    f.ok("rename", json!({"old": "one", "new": "uno"}));
    // A former name still has its history.
    assert!(
        !f.ok("history", json!({"name": "one"}))["entries"]
            .as_array()
            .unwrap()
            .is_empty()
    );
}

#[test]
fn large_inputs_are_truncated_in_the_log() {
    let f = fx();
    let big = format!("(def big \"{}\")", "x".repeat(2 << 20));
    assert_eq!(f.err("define", json!({ "source": big })), "mcp.too_large");
    let line = std::fs::read_to_string(f.dir.join("interactions.jsonl")).unwrap();
    assert!(line.len() < 1000, "{} bytes", line.len());
    let v: Value = serde_json::from_str(line.lines().last().unwrap()).unwrap();
    assert!(v["input"]["truncated"].as_u64().unwrap() > 2 << 20, "{v}");
    // Small inputs are logged whole.
    f.ok("eval", json!({"expr": "1"}));
    assert_eq!(f.log_lines().last().unwrap()["input"], json!({"expr": "1"}));
}

#[test]
fn notes_are_hidden_until_asked_for() {
    let f = fx();
    f.ok("define", json!({"source": format!("{LIST}\n{LENGTH}")}));
    // No notes: no marker, no count.
    let v = f.ok("view", json!({"name": "length"}));
    assert!(v.get("notes").is_none(), "{v}");
    assert!(f.ok("ls", json!({}))["items"][1].get("notes").is_none());

    assert_eq!(
        f.ok(
            "note_add",
            json!({"name": "length", "text": "O(n); walks the list"})
        ),
        json!({"id": 1})
    );
    assert_eq!(
        f.ok(
            "note_add",
            json!({"name": "length", "text": "not tail recursive"})
        ),
        json!({"id": 2})
    );
    let v = f.ok("view", json!({"name": "length"}));
    assert_eq!(v["notes"], "; notes: 2, 38 chars");
    assert!(!v.to_string().contains("walks the list"), "{v}");
    assert_eq!(f.ok("ls", json!({}))["items"][1]["notes"], 2);

    let ns = f.ok("notes", json!({"name": "length"}));
    assert_eq!(ns["notes"][0]["id"], 1);
    assert_eq!(ns["notes"][0]["text"], "O(n); walks the list");
    assert_eq!(ns["notes"][0]["stale"], false);
    assert_eq!(ns["notes"][0]["at"], v["item"]["hash"]);

    let found = f.ok("find", json!({"pattern": "tail", "docs": true}));
    assert_eq!(found["items"][0]["name"], "length");
    assert_eq!(found["items"][0]["matched_notes"], json!([2]));
    assert!(!found.to_string().contains("not tail recursive"), "{found}");
    assert_eq!(
        f.err("find", json!({"pattern": "", "docs": true})),
        "notes.empty"
    );

    assert_eq!(
        f.ok(
            "note_edit",
            json!({"name": "length", "id": 1, "text": "O(n)"})
        ),
        json!({})
    );
    assert_eq!(
        f.ok("note_delete", json!({"name": "length", "id": 2})),
        json!({})
    );
    assert_eq!(
        f.ok("notes", json!({"name": "length"}))["notes"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(
        f.err("note_delete", json!({"name": "length", "id": 2})),
        "notes.unknown_id"
    );
    assert_eq!(
        f.err("note_add", json!({"name": "length", "text": " "})),
        "notes.empty"
    );
    assert_eq!(f.err("notes", json!({"name": "lenght"})), "store.not_found");
}
