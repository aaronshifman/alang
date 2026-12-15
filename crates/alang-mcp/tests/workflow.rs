//! W1a: `dry_run` on define/update/fill and the `context` tool, through `tools::dispatch` on
//! the worker as the server calls them.
#![allow(clippy::result_large_err)]

use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::Duration;

use alang_mcp::{Reply, Worker, tools};
use serde_json::{Value, json};

/// The longest any call may take before the test fails instead of hanging.
const WAIT: Duration = Duration::from_secs(120);

/// An image with std, made once for this binary and copied by each fixture (as
/// `debug_redefine.rs`'s `template`).
fn template() -> &'static Path {
    static T: OnceLock<PathBuf> = OnceLock::new();
    T.get_or_init(|| {
        let tmp = Path::new(env!("CARGO_TARGET_TMPDIR"));
        let dir = tempfile::Builder::new()
            .prefix("alang-w1a-tpl-")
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
        let p = tmp.join("alang-w1a-workflow-template.db");
        std::fs::rename(&built, &p).unwrap();
        p
    })
}

struct Fx {
    w: Worker,
    dir: tempfile::TempDir,
}

/// A copy of the template image, with `defs` defined (unless empty).
fn fx(defs: &str) -> Fx {
    let dir = tempfile::Builder::new()
        .prefix("alang-mcp-w1a-")
        .tempdir()
        .unwrap();
    let p = dir.path().join("code.db");
    std::fs::copy(template(), &p).unwrap();
    let w = Worker::open(p).unwrap();
    // A generous check budget, so a slow machine never turns a verdict into `unchecked`.
    w.call_blocking(|st| {
        st.check_time = Some(Duration::from_secs(60));
        Ok(Value::Null)
    })
    .unwrap();
    let f = Fx { w, dir };
    if !defs.is_empty() {
        f.ok("define", json!({ "source": defs }));
    }
    f
}

impl Fx {
    /// `tool` through the worker, failing the test after `WAIT` instead of hanging.
    fn call(&self, tool: &str, input: Value) -> Reply {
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
        self.call(tool, input)
            .unwrap_or_else(|ds| panic!("{tool}: {ds:#?}"))
    }

    fn err(&self, tool: &str, input: Value) -> String {
        match self.call(tool, input) {
            Ok(v) => panic!("{tool}: expected an error, got {v}"),
            Err(ds) => ds[0].code.clone(),
        }
    }

    /// The server's in-memory state a dry run must not touch.
    fn generation(&self) -> u64 {
        self.w
            .call_blocking(|st| Ok(json!(st.generation)))
            .unwrap()
            .as_u64()
            .unwrap()
    }

    fn failed_defines(&self) -> usize {
        self.w
            .call_blocking(|st| Ok(json!(st.failed_defines.len())))
            .unwrap()
            .as_u64()
            .unwrap() as usize
    }

    /// What a reader of the image sees: names (with hashes and types) and todo.
    fn image(&self) -> Value {
        json!({ "ls": self.ok("ls", json!({})), "todo": self.ok("todo", json!({})) })
    }

    fn log_lines(&self) -> Vec<Value> {
        let text = std::fs::read_to_string(alang_mcp::log::path(&self.dir.path().join("code.db")))
            .unwrap();
        text.lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect()
    }
}

/// `input` with `dry_run: true`.
fn dry(mut input: Value) -> Value {
    input["dry_run"] = json!(true);
    input
}

/// A real reply as the dry run of the same call replies: with `"dry_run": true`.
fn as_dry(mut real: Value) -> Value {
    assert!(real.get("dry_run").is_none(), "{real}");
    real["dry_run"] = json!(true);
    real
}

#[test]
fn a_dry_run_update_reports_moved_and_todo_and_keeps_nothing() {
    let f = fx("(def one 1)\n(def two (+ one 1))");
    let (before, generation) = (f.image(), f.generation());
    let input = json!({"name": "one", "source": "(def one \"s\")"});
    let d = f.ok("update", dry(input.clone()));
    assert_eq!(d["dry_run"], true, "{d}");
    assert_eq!(d["moved"][0]["name"], "one", "{d}");
    assert_eq!(d["moved"][0]["old_type"], "Int", "{d}");
    assert_eq!(d["moved"][0]["new_type"], "String", "{d}");
    assert_eq!(d["todo"][0]["name"], "two", "{d}");
    assert_eq!(f.image(), before);
    assert_eq!(f.generation(), generation);
    let real = f.ok("update", input);
    assert_eq!(as_dry(real), d);
    assert!(f.generation() > generation);
    assert_ne!(f.image(), before);
}

#[test]
fn a_dry_run_define_leaves_a_new_name_unbound() {
    let f = fx("");
    let src = "(def fresh (fn (x) (+ x 1)))\n\
               (spec fresh : (-> Int Int) (prop next (fn (x) (eq (fresh x) (+ 1 x)))))";
    let d = f.ok("define", dry(json!({ "source": src })));
    assert_eq!(d["dry_run"], true, "{d}");
    assert!(
        d["items"]
            .as_array()
            .unwrap()
            .iter()
            .any(|i| i["name"] == "fresh"),
        "{d}"
    );
    // The checks ran inside the dry run.
    assert_eq!(d["checks"][0]["property"], "fresh/next", "{d}");
    assert_eq!(d["checks"][0]["status"], "passed", "{d}");
    assert_eq!(f.err("view", json!({"name": "fresh"})), "store.not_found");
    let real = f.ok("define", json!({ "source": src }));
    assert_eq!(as_dry(real), d);
}

#[test]
fn a_dry_run_fill_keeps_the_hole() {
    let holed = "(def f : (-> Int Int) (fn (x) (+ x ?)))";
    let f = fx(holed);
    let before = f.image();
    let input = json!({"name": "f", "hole": "1", "source": "x"});
    let d = f.ok("fill", dry(input.clone()));
    assert_eq!(d["dry_run"], true, "{d}");
    assert_eq!(d["moved"][0]["name"], "f", "{d}");
    assert_eq!(d["todo"], json!([]), "{d}");
    assert_eq!(f.image(), before);
    assert_eq!(f.ok("view", json!({"name": "f"}))["source"], holed);
    assert_eq!(as_dry(f.ok("fill", input)), d);
}

#[test]
fn a_failing_dry_run_gives_the_real_error() {
    let f = fx("(def one 1)\n(def two (+ one 1))");
    let cases = [
        (
            "update",
            json!({"name": "one", "source": "(def one (+ 1 \"s\"))"}),
        ),
        ("update", json!({"name": "nope", "source": "(def nope 1)"})),
        ("fill", json!({"name": "one", "hole": "1", "source": "2"})),
        ("define", json!({"source": "(def one 2)"})),
        ("define", json!({"source": "(def three (+ two \"s\"))"})),
        ("define", json!({"source": "(def four (+ one 1)"})),
    ];
    for (tool, input) in cases {
        let d = f.call(tool, dry(input.clone())).unwrap_err();
        let real = f.call(tool, input.clone()).unwrap_err();
        assert_eq!(d, real, "{tool} {input}");
    }
}

#[test]
fn a_failing_dry_run_define_is_not_remembered() {
    let f = fx("");
    let bad = "(def helper (+ 1 \"s\"))\n(def user (fn () (helper)))";
    f.call("define", dry(json!({ "source": bad }))).unwrap_err();
    assert_eq!(f.failed_defines(), 0);
    let ds = f
        .call("define", json!({"source": "(def z (helper))"}))
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_var", "{ds:?}");
    assert!(
        !ds[0]
            .hint
            .as_deref()
            .unwrap_or_default()
            .contains("was in a define that failed"),
        "{ds:?}"
    );
    // The real failing define of `z` is remembered (A1 D-2), and so is the real `bad` one.
    assert_eq!(f.failed_defines(), 1);
    f.call("define", json!({ "source": bad })).unwrap_err();
    assert_eq!(f.failed_defines(), 3);
}

#[test]
fn a_dry_run_leaves_debug_sessions_live() {
    let f = fx("(def g (fn (n) (* n 2)))\n(def h (fn (x) (+ 0 (g x))))");
    let r = f.ok("debug_start", json!({ "expr": "(h 1)" }));
    let id = r["session"].as_u64().unwrap();
    let generation = f.generation();
    let g3 = json!({"name": "g", "source": "(def g (fn (n) (* n 3)))"});
    f.ok("update", dry(g3.clone()));
    f.ok("define", dry(json!({"source": "(def k 1)"})));
    f.ok("debug_step", json!({ "session": id, "mode": "step" }));
    assert_eq!(f.generation(), generation);
    // A real change makes it stale, as before.
    f.ok("update", g3);
    assert_eq!(
        f.err("debug_step", json!({ "session": id, "mode": "step" })),
        "debug.stale"
    );
}

#[test]
fn a_dry_run_is_logged() {
    let f = fx("");
    f.ok("define", dry(json!({"source": "(def k 1)"})));
    let last = f.log_lines().pop().unwrap();
    assert_eq!(last["tool"], "define", "{last}");
    assert_eq!(last["input"]["dry_run"], true, "{last}");
    assert_eq!(last["result"]["dry_run"], true, "{last}");
}

#[test]
fn dry_run_is_documented() {
    let schemas = [
        serde_json::to_value(rmcp::schemars::schema_for!(tools::DefineParams)).unwrap(),
        serde_json::to_value(rmcp::schemars::schema_for!(tools::UpdateParams)).unwrap(),
        serde_json::to_value(rmcp::schemars::schema_for!(tools::FillParams)).unwrap(),
    ];
    for s in schemas {
        assert!(s["properties"]["dry_run"]["description"].is_string(), "{s}");
    }
}

#[test]
fn a_failing_dry_run_define_gets_the_real_hints() {
    // A real failing define remembers its own binders before `route` adds the failed-define
    // hints, and a dry run does not. That cannot change its own errors: a hint goes only on a
    // `resolve.unknown_var` for X when a remembered name is X or ends in `.X`, and the
    // resolver finds the batch's own binders by exactly those rules (several: ambiguous), so
    // a batch's binders never make an unknown variable of its own. Each case is compared, hints
    // included, after the real one before it was remembered.
    let f = fx("");
    let cases = [
        // Bare `f` resolves to the batch's `a.f`: a type error, no hint.
        "(def a.f 1)\n(def g (f))",
        // Two batch binders end in `.f`: ambiguous, not unknown.
        "(def a.f 1)\n(def b.f 2)\n(def k (+ f 1))",
        // Unknown `m.f.f`; the real one remembers `m.f`.
        "(def m.f 1)\n(def k2 (+ m.f.f 1))",
        // Unknown `m.f`: both hinted from the `m.f` remembered above.
        "(namespace n)\n(def f 1)\n(def k3 (+ m.f 1))",
        // Rebinding the remembered `m.f` (a real one replaces its message) and an unknown name.
        "(def m.f 2)\n(def k4 (+ zz 1))",
    ];
    for src in cases {
        let d = f.call("define", dry(json!({ "source": src }))).unwrap_err();
        let real = f.call("define", json!({ "source": src })).unwrap_err();
        assert_eq!(d, real, "{src}");
    }
    let ds = f
        .call("define", dry(json!({"source": cases[3]})))
        .unwrap_err();
    assert!(
        ds[0]
            .hint
            .as_deref()
            .unwrap_or_default()
            .contains("`m.f` was in a define that failed"),
        "{ds:?}"
    );
}

const CTX: &str = "(def twice (fn (n) (* 2 n)))
(spec twice : (-> Int Int) (prop even (fn (n) (eq (% (twice n) 2) 0))))
(law twice-add (fn (n) (eq (twice n) (+ n n))))
(def spin (fn (n) (if (<= n 0) 0 (spin (- n 1)))))
(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))
(assume-total down)
(data Shape (Circle Int) (Square Int))
(def area (fn (s) (match s ((Circle r) (* r r)) ((Square w) (* w w)))))";

fn item_names(list: &Value) -> Vec<String> {
    list["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| i["name"].as_str().unwrap().to_string())
        .collect()
}

fn is_short_hex(v: &Value) -> bool {
    v.as_str()
        .is_some_and(|s| (8..64).contains(&s.len()) && s.chars().all(|c| c.is_ascii_hexdigit()))
}

#[test]
fn context_of_a_definition() {
    let f = fx(CTX);
    f.w.call_blocking(|st| {
        st.cb.lock("twice").map_err(|d| vec![d])?;
        Ok(Value::Null)
    })
    .unwrap();
    let c = f.ok("context", json!({"name": "twice"}));
    assert_eq!(c["kind"], "term", "{c}");
    assert_eq!(c["name"], "twice", "{c}");
    assert_eq!(c["type"], "(-> Int Int)", "{c}");
    assert!(is_short_hex(&c["hash"]), "{c}");
    assert_eq!(
        (c["notes"].clone(), c["holes"].clone()),
        (json!(0), json!(0))
    );
    assert!(c.get("source").is_none() && c.get("todo").is_none(), "{c}");
    let s = &c["specs"];
    assert_eq!(s["status"], "checked", "{c}");
    let p = &s["properties"]["items"][0];
    assert_eq!(
        (&p["name"], &p["status"], &p["lock"]),
        (&json!("twice/even"), &json!("passed"), &json!("locked")),
        "{c}"
    );
    assert_eq!(s["laws"]["items"], json!(["twice-add"]), "{c}");
    assert_eq!(s["refines"]["items"], json!([]), "{c}");
    // A spec row binds by name, so it is not a dependent; the law that calls `twice` is.
    let deps = item_names(&c["dependents"]);
    assert!(deps.contains(&"twice-add".to_string()), "{c}");
    assert_eq!(c["dependents"]["items"][0]["kind"], "law", "{c}");
    // Effect rows show; a claim shows.
    let spin = f.ok("context", json!({"name": "spin"}));
    assert_eq!(spin["type"], "(-> Int (! [div] Int))", "{spin}");
    assert_eq!(spin["specs"]["status"], "none", "{spin}");
    let down = f.ok("context", json!({"name": "down"}));
    assert_eq!(
        down["specs"]["assume_total"],
        json!({"stale": false}),
        "{down}"
    );
    assert_eq!(f.err("context", json!({"name": "nope"})), "store.not_found");
    // A spec row and a law: their own result and lock.
    let row = f.ok("context", json!({"name": "twice/even"}));
    assert_eq!(row["kind"], "spec", "{row}");
    assert_eq!(row["specs"]["status"], "checked", "{row}");
    assert_eq!(row["lock"], "locked", "{row}");
    let law = f.ok("context", json!({"name": "twice-add"}));
    assert_eq!(law["kind"], "law", "{law}");
    assert_eq!(law["specs"]["status"], "checked", "{law}");
    assert!(law.get("lock").is_none(), "{law}");
}

#[test]
fn a_refines_law_shows_in_both_contexts() {
    let f = fx(
        "(def isort (fn (n) (+ n 0)))\n(def fsort (fn (n) (isort n)))\n(refines agree fsort isort)",
    );
    for n in ["fsort", "isort"] {
        let c = f.ok("context", json!({ "name": n }));
        assert_eq!(c["specs"]["refines"]["items"], json!(["agree"]), "{n}: {c}");
        assert_eq!(c["specs"]["laws"]["items"], json!([]), "{n}: {c}");
    }
}

#[test]
fn context_is_read_only() {
    let f = fx(CTX);
    let (before, generation, failed) = (f.image(), f.generation(), f.failed_defines());
    for n in ["twice", "twice/even", "twice-add", "Shape", "down"] {
        f.ok("context", json!({ "name": n }));
    }
    assert_eq!(f.image(), before);
    assert_eq!(f.generation(), generation);
    assert_eq!(f.failed_defines(), failed);
}

#[test]
fn context_of_a_data_type() {
    let f = fx(CTX);
    let c = f.ok("context", json!({"name": "Shape"}));
    assert_eq!(c["kind"], "data", "{c}");
    assert_eq!(item_names(&c["dependents"]), ["area"], "{c}");
    assert!(c.get("specs").is_none(), "{c}");
}

#[test]
fn context_of_a_member_with_a_todo_dependent() {
    let f = fx("(def f : (-> Int Int) (fn (x) (+ x ?)))\n(def g (fn (y) (f y)))");
    let c = f.ok("context", json!({"name": "f"}));
    assert_eq!(c["holes"], 1, "{c}");
    assert!(c["todo"].as_str().unwrap().starts_with("type.hole"), "{c}");
    let g = &c["dependents"]["items"][0];
    assert_eq!(g["name"], "g", "{c}");
    assert!(
        g["todo"]
            .as_str()
            .unwrap()
            .starts_with("type.hole_dependency"),
        "{c}"
    );
    // An old member, by the hash prefix results showed, still has its todo dependent.
    let f = fx("(def one 1)\n(def two (+ one 1))");
    let old = f.ok("context", json!({"name": "one"}))["hash"].clone();
    f.ok(
        "update",
        json!({"name": "one", "source": "(def one \"s\")"}),
    );
    let c = f.ok("context", json!({ "name": old }));
    assert_eq!(c["hash"], old, "{c}");
    let two = c["dependents"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|d| d["name"] == "two")
        .unwrap_or_else(|| panic!("{c}"))
        .clone();
    assert!(
        two["todo"].as_str().unwrap().starts_with("type.mismatch"),
        "{c}"
    );
}

#[test]
fn context_by_hash_prefix_and_full_hashes() {
    let f = fx(CTX);
    let c = f.ok("context", json!({"name": "area"}));
    assert_eq!(f.ok("context", json!({"name": c["hash"].clone()})), c);
    let full = f.ok("context", json!({"name": "area", "full_hashes": true}));
    assert_eq!(full["hash"].as_str().map(str::len), Some(64), "{full}");
    let dep = &full["dependencies"]["items"][0];
    assert_eq!(dep["hash"].as_str().map(str::len), Some(64), "{full}");
}

#[test]
fn context_lists_stop_at_50_with_more() {
    let users: String = (0..60)
        .map(|i| format!("(def u{i} (+ base {i}))\n"))
        .collect();
    let f = fx(&format!("(def base 1)\n{users}"));
    let c = f.ok("context", json!({"name": "base"}));
    assert_eq!(
        c["dependents"]["items"].as_array().unwrap().len(),
        50,
        "{c}"
    );
    assert_eq!(c["dependents"]["more"], 10, "{c}");
    assert!(c["dependencies"].get("more").is_none(), "{c}");
}
