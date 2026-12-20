#![allow(clippy::result_large_err)]

use std::path::PathBuf;

use alang_mcp::{Reply, Worker, tools};
use serde_json::{Value, json};

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))";
const LENGTH: &str = "(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))";

/// A fresh codebase in a temporary directory, removed when dropped.
struct Fx {
    w: Worker,
    dir: tempfile::TempDir,
}

fn fx() -> Fx {
    let dir = tempfile::Builder::new()
        .prefix("alang-mcp-")
        .tempdir()
        .unwrap();
    let w = Worker::open(dir.path().join("code.db")).unwrap();
    // A generous check budget (as `ALANG_CHECK_TIME_MS` would set), so a slow machine never
    // turns a verdict into `unchecked`.
    w.call_blocking(|st| {
        st.check_time = Some(std::time::Duration::from_secs(60));
        Ok(Value::Null)
    })
    .unwrap();
    Fx { w, dir }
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
        let text = std::fs::read_to_string(alang_mcp::log::path(&self.dir.path().join("code.db")))
            .unwrap();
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

/// A hash as results show it (A1 T9): its shortest unambiguous prefix, 8+ hex digits.
fn is_short_hex(v: &Value) -> bool {
    v.as_str()
        .is_some_and(|s| (8..64).contains(&s.len()) && s.chars().all(|c| c.is_ascii_hexdigit()))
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
    // Member 0 has no `index`; its hash is short (A1 T9).
    assert!(items[0].get("index").is_none(), "{}", items[0]);
    assert!(is_short_hex(&items[0]["hash"]), "{}", items[0]["hash"]);
    assert_eq!(items[1]["kind"], "term");
    assert_eq!(items[1]["name"], "length");
    assert_eq!(items[1]["type"], "(forall (a) (-> (List a) Int))");
    assert_eq!(
        f.err("define", json!({"source": "(def length 1)"})),
        "store.name_exists"
    );
}

#[test]
fn define_marks_an_inferred_effect_row() {
    let f = fx();
    let r = f.ok(
        "define",
        json!({ "source": "(def fizz : (-> Int String) (fn (n) (if (eq (% n 3) 0) \"Fizz\" (show n))))\n(def plain (fn (n) (% n 3)))" }),
    );
    assert_eq!(r["items"][0]["name"], "fizz", "{r}");
    assert_eq!(r["items"][0]["type"], "(-> Int (! [exn] String))", "{r}");
    assert_eq!(r["items"][0]["effects_inferred"], true, "{r}");
    assert!(
        r["items"][1].get("effects_inferred").is_none(),
        "unannotated: not marked: {r}"
    );
}

/// A `main` that leaves a declared effect unhandled is defined, with a warning that build and
/// eval will refuse it (Q1).
#[test]
fn defining_a_main_with_an_unhandled_effect_warns() {
    let f = fx();
    let r = f.ok(
        "define",
        json!({ "source": "(effect Walk (step : (-> Unit)))\n(def main (fn () (step)))" }),
    );
    let w = &r["warnings"][0];
    assert_eq!(w["code"], "effect.main_unhandled", "{r}");
    assert_eq!(w["severity"], "warning");
    assert!(w["message"].as_str().unwrap().contains("Walk"), "{r}");
    assert!(w["hint"].as_str().unwrap().contains("(handle"), "{r}");
    // A handled main gets no warning; nor does a non-main.
    let r = f.ok(
        "define",
        json!({ "source": "(def app.main (fn () (handle (step) (step (k) (k unit)))))\n(def helper (fn () (step)))" }),
    );
    assert!(r.get("warnings").is_none(), "{r}");
}

/// `update` marks an inferred effect row on the updated name's `moved` entry and warns about a
/// `main` that leaves an effect unhandled, as `define` does (F2 Task 17).
#[test]
fn update_marks_an_inferred_row_and_warns_about_main() {
    // The `moved` entry for `name`, found by name: an update may move dependents too.
    fn moved<'a>(r: &'a Value, name: &str) -> &'a Value {
        r["moved"]
            .as_array()
            .and_then(|m| m.iter().find(|e| e["name"] == name))
            .unwrap_or_else(|| panic!("no moved entry for {name}: {r}"))
    }
    let f = fx();
    f.ok(
        "define",
        json!({ "source": "(effect Walk (step : (-> Unit)))\n(def fizz : (-> Int String) (fn (n) (show n)))\n(def main (fn () unit))" }),
    );
    let r = f.ok(
        "update",
        json!({ "name": "fizz", "source": "(def fizz : (-> Int String) (fn (n) (if (eq (% n 3) 0) \"Fizz\" (show n))))" }),
    );
    assert_eq!(moved(&r, "fizz")["effects_inferred"], true, "{r}");
    assert!(r.get("warnings").is_none(), "{r}");
    let r = f.ok(
        "update",
        json!({ "name": "main", "source": "(def main (fn () (step)))" }),
    );
    assert!(moved(&r, "main").get("effects_inferred").is_none(), "{r}");
    let w = &r["warnings"][0];
    assert_eq!(w["code"], "effect.main_unhandled", "{r}");
    assert_eq!(w["severity"], "warning");
    assert!(w["message"].as_str().unwrap().contains("Walk"), "{r}");
    assert!(w["hint"].as_str().unwrap().contains("(handle"), "{r}");
}

/// R3.2: an update that changes a definition's type says so on its moved entry.
#[test]
fn update_reports_a_type_change() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def len (fn (x) 0))\n(def user (fn () (len 1)))"}),
    );
    let r = f.ok(
        "update",
        json!({"name": "len", "source": "(def len (fn (x) \"zero\"))"}),
    );
    let m = r["moved"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["name"] == "len")
        .unwrap()
        .clone();
    assert_eq!(m["old_type"], json!("(forall (a) (-> a Int))"), "{m}");
    assert_eq!(m["new_type"], json!("(forall (a) (-> a String))"), "{m}");
    // Same type: no fields.
    let r = f.ok(
        "update",
        json!({"name": "len", "source": "(def len (fn (y) \"none\"))"}),
    );
    let m = r["moved"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["name"] == "len")
        .unwrap()
        .clone();
    assert!(
        m.get("old_type").is_none() && m.get("new_type").is_none(),
        "{m}"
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
    assert!(is_short_hex(&moved[0]["new"]), "{r}");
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

/// `fill` replies as `update` does, and filling the last hole empties `todo` (TH1).
#[test]
fn fill_tool_matches_update_reply_shape() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def f : (-> Int Int) (fn (x) (+ x ?)))"}),
    );
    let todo = f.ok("todo", json!({}));
    let h = &todo["items"][0]["holes"][0];
    assert_eq!(h["label"], "?1", "{todo}");
    assert_eq!(h["number"], 1);
    assert_eq!(h["name"], Value::Null);
    assert_eq!(h["expected"], "Int");
    assert_eq!(h["locals"][0], json!({"name": "x", "type": "Int"}));
    assert_eq!(h["candidates"][0], "x");
    assert!(h["effects"].is_string(), "{todo}");
    assert!(h["paths"][0].is_string(), "{todo}");
    let r = f.ok("fill", json!({"name": "f", "hole": "1", "source": "x"}));
    let mut keys: Vec<&str> = r.as_object().unwrap().keys().map(|k| k.as_str()).collect();
    keys.sort();
    assert_eq!(keys, ["checks", "moved", "todo"], "{r}");
    assert_eq!(r["moved"][0]["name"], "f", "{r}");
    assert_eq!(f.ok("todo", json!({}))["items"], json!([]));
    assert_eq!(
        f.err("fill", json!({"name": "f", "hole": "1", "source": "x"})),
        "store.no_such_hole"
    );
}

/// A fill that leaves a hole replies with its report, numbered as `todo` then numbers it.
#[test]
fn a_fill_that_leaves_a_hole_reports_it() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def g : (-> Int Int Int) (fn (x y) (+ ? (* ? y))))"}),
    );
    let r = f.ok("fill", json!({"name": "g", "hole": "1", "source": "x"}));
    assert_eq!(r["todo"][0]["name"], "g", "{r}");
    let h = &r["todo"][0]["holes"][0];
    assert_eq!(h["label"], "?1", "{r}");
    assert_eq!(h["expected"], "Int", "{r}");
    let todo = f.ok("todo", json!({}));
    assert_eq!(todo["items"][0]["holes"], r["todo"][0]["holes"], "{todo}");
    let v = f.ok("view", json!({"name": "g"}));
    assert_eq!(
        v["source"], "(def g : (-> Int Int Int) (fn (x y) (+ x (* ? y))))",
        "{v}"
    );
}

/// `define` reports its todo entries, and `view` the holes with their spans (TH1).
#[test]
fn view_and_define_show_holes() {
    let f = fx();
    let d = f.ok("define", json!({"source": "(def f (fn (x) ?))\n(def k 1)"}));
    assert_eq!(d["todo"][0]["name"], "f", "{d}");
    assert!(
        d["todo"][0]["reason"]
            .as_str()
            .unwrap()
            .starts_with("type.hole"),
        "{d}"
    );
    assert_eq!(d["todo"][0]["holes"][0]["label"], "?1", "{d}");
    let v = f.ok("view", json!({"name": "f"}));
    assert_eq!(v["holes"][0]["label"], "?1", "{v}");
    let span = &v["holes"][0]["spans"][0];
    for k in ["start", "end", "line", "column"] {
        assert!(span[k].is_number(), "{k}: {v}");
    }
    // Nothing with no holes grows a `holes` or `todo` field.
    assert!(f.ok("view", json!({"name": "k"})).get("holes").is_none());
    assert!(
        f.ok("define", json!({"source": "(def j 1)"}))
            .get("todo")
            .is_none()
    );
}

/// A property over code with holes is `unchecked` ("has holes"); the others still run (TH1).
#[test]
fn check_summarises_a_holed_property_as_unchecked() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def f : (-> Int Int) (fn (x) (+ x ?)))\n(def g (fn (x) x))\n\
                (law f-same (fn (x) (eq (f x) (f x))))\n(law g-id (fn (x) (eq (g x) x)))"}),
    );
    let v = f.ok("check", json!({}));
    assert_eq!(v["summary"]["passed"], 1, "{v}");
    assert_eq!(v["summary"]["unchecked"], json!(["f-same"]), "{v}");
    let held = v["checks"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["property"] == "f-same")
        .unwrap();
    assert_eq!(held["status"], "unchecked", "{v}");
    assert_eq!(held["fault"], "has holes", "{v}");
}

/// A reader error in a single expression (eval, debug_eval, debug_start, a type pattern)
/// names no top-level form; `define` of a source of forms still does (F2 Task 17).
#[test]
fn a_reader_error_in_one_expression_names_no_form() {
    let f = fx();
    let message = |tool: &str, input: Value| match f.call(tool, input) {
        Ok(v) => panic!("{tool}: expected an error, got {v}"),
        Err(ds) => ds[0].message.clone(),
    };
    let session = f.ok("debug_start", json!({"expr": "(+ 1 2)"}))["session"].clone();
    for (tool, input) in [
        ("eval", json!({"expr": "(+ 1"})),
        (
            "debug_eval",
            json!({"session": session, "frame": 0, "expr": "(+ 1"}),
        ),
        ("debug_start", json!({"expr": "(+ 1"})),
        ("find", json!({"pattern": "(-> Int"})),
    ] {
        let m = message(tool, input);
        assert!(!m.contains("top-level form"), "{tool}: {m}");
        assert!(m.ends_with("(line 1, column 1)"), "{tool}: {m}");
    }
    let m = message("define", json!({"source": "(def a 1)\n(def b (+ 1 2)"}));
    assert!(
        m.ends_with("(in top-level form 2, line 2, column 1)"),
        "{m}"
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

/// A printed value is bounded as captured output is: past `MAX_VALUE` bytes it is cut, with a
/// marker giving the full length (review R4).
#[test]
fn eval_bounds_the_printed_value() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": format!("{LIST}\n(def build (fn (n acc) (if (eq n 0) acc (build (- n 1) (Cons n acc)))))")}),
    );
    let r = f.ok("eval", json!({"expr": "(build 200000 (Nil))"}));
    let v = r["value"].as_str().unwrap();
    assert!(v.starts_with("(Cons 1 (Cons 2 "), "{}", &v[..40]);
    let marker = v.rfind("…[value truncated: ").expect("a marker");
    assert!(marker <= tools::MAX_VALUE + 1, "{marker}");
    let tail = &v[marker..];
    let total: usize = tail
        .split(" bytes in all")
        .next()
        .and_then(|t| t.rsplit(' ').next())
        .and_then(|n| n.parse().ok())
        .unwrap_or_else(|| panic!("{tail}"));
    assert!(total > 2 * tools::MAX_VALUE, "{tail}");
    assert!(
        tail.contains(&format!("{} more bytes", total - (marker - 1))),
        "{tail}"
    );
    // A small value is untouched.
    assert_eq!(
        f.ok("eval", json!({"expr": "(build 2 (Nil))"}))["value"],
        "(Cons 1 (Cons 2 (Nil)))"
    );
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
fn do_and_cond_evaluate_and_begin_and_progn_point_at_do() {
    let f = fx();
    let v = f.ok("eval", json!({ "expr": "(do (println \"a\") 1)" }));
    assert_eq!(v["value"], "1");
    let v = f.ok("eval", json!({ "expr": "(cond ((< 1 2) 1) (else 2))" }));
    assert_eq!(v["value"], "1");
    for name in ["begin", "progn"] {
        let ds = f
            .call("eval", json!({ "expr": format!("({name} 1)") }))
            .unwrap_err();
        let want = format!(
            "alang has no `{name}`: sequence with (do E1 … En), whose value is the last one's"
        );
        assert_eq!(ds[0].hint.as_deref(), Some(want.as_str()));
    }
}

#[test]
fn a_let_that_names_itself_points_at_letrec() {
    let f = fx();
    let ds = f
        .call(
            "define",
            json!({"source": "(def f (fn (n) (let ((go (fn (k) (go k)))) (go n))))"}),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_var");
    assert_eq!(
        ds[0].hint.as_deref(),
        Some(
            "a let binding can't see itself; for a recursive local function use \
             (letrec ((go (fn …))) …)"
        )
    );
    // Not a function: rename it. The hint stands even for a name std has.
    let ds = f
        .call(
            "define",
            json!({"source": "(def g (fn (n) (let ((string-split (+ string-split 1))) string-split)))"}),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_var");
    assert_eq!(
        ds[0].hint.as_deref(),
        Some("a let binding can't see itself; bind the earlier value under another name")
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

    // This `List` is structurally std's, so it shares that type's member, and std's list
    // functions depend on it too.
    let deps = names(&f.ok("dependents", json!({"name": "List"}))["items"]);
    assert!(deps.iter().any(|n| n == "lib.std.list.map"), "{deps:?}");
    let own: Vec<&String> = deps.iter().filter(|n| !n.starts_with("lib.")).collect();
    assert_eq!(own, ["length"]);
    // Every name of that member is listed.
    assert_eq!(
        names(&f.ok("dependencies", json!({"name": "length"}))["items"]),
        ["List", "lib.std.list.List"]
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
    assert!(is_short_hex(&entries[1]["new"]), "{h}");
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

/// A definition with locked properties is not renamed: the locks would move off the name a
/// human locked, which could then be defined again without them (review R2).
#[test]
fn rename_refuses_a_definition_with_locked_properties() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def k (fn (x) (* x x)))\n(spec k : (-> Int Int) (prop nonneg (fn (x) (>= (k x) 0))))"}),
    );
    f.w.call_blocking(|st| {
        st.cb.lock("k").map_err(|d| vec![d])?;
        Ok(Value::Null)
    })
    .unwrap();
    let ds = f
        .call("rename", json!({"old": "k", "new": "k-old"}))
        .unwrap_err();
    assert_eq!(ds[0].code, "spec.locked", "{ds:?}");
    assert!(ds[0].message.contains("`k/nonneg`"), "{}", ds[0].message);
    assert!(
        ds[0]
            .hint
            .as_deref()
            .is_some_and(|h| h.contains("alang unlock")),
        "{ds:?}"
    );
    assert_eq!(f.err("view", json!({"name": "k-old"})), "store.not_found");
    let v = f.ok("view", json!({"name": "k"}));
    assert_eq!(v["spec"]["locks"][0]["property"], "k/nonneg", "{v}");
}

#[test]
fn rename_respects_kind() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": format!("{LIST}\n(def one 1)\n(spec one : Int (prop p (fn () (eq one 1))))")}),
    );
    // A kind that disagrees with the name is not quietly replaced by the guessed one.
    assert_eq!(
        f.err(
            "rename",
            json!({"old": "one", "new": "Uno", "kind": "data"})
        ),
        "store.not_found"
    );
    // Specs, laws and assumptions are not renamed here: they move with their definition.
    for kind in ["spec", "law", "assumption"] {
        let ds = f
            .call("rename", json!({"old": "one", "new": "uno", "kind": kind}))
            .unwrap_err();
        assert_eq!(ds[0].code, "mcp.bad_params", "{kind}: {ds:?}");
        assert!(ds[0].message.contains(kind), "{}", ds[0].message);
    }
    assert_eq!(
        f.err(
            "rename",
            json!({"old": "one", "new": "uno", "kind": "nope"})
        ),
        "mcp.bad_params"
    );
    assert!(f.call("view", json!({"name": "uno"})).is_err());
    assert_eq!(
        f.ok(
            "rename",
            json!({"old": "one", "new": "uno", "kind": "term"})
        ),
        json!({})
    );
    assert_eq!(
        f.ok(
            "rename",
            json!({"old": "List", "new": "Seq", "kind": "data"})
        ),
        json!({})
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
    assert_eq!(
        binary,
        std::path::absolute(f.dir.path().join("prog")).unwrap()
    );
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
    let text =
        std::fs::read_to_string(alang_mcp::log::path(&f.dir.path().join("code.db"))).unwrap();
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
    std::fs::create_dir_all(f.dir.path().join("sub")).unwrap();
    let abs_db = f.dir.path().join("code.db").to_string_lossy().into_owned();
    for out in [
        "",
        "code.db",
        "./code.db",
        "sub/../code.db",
        abs_db.as_str(),
        "code.db-wal",
        "code.db-shm",
        "code.db-journal",
        "code.db.interactions.jsonl",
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
    let line =
        std::fs::read_to_string(alang_mcp::log::path(&f.dir.path().join("code.db"))).unwrap();
    assert!(line.len() < 1000, "{} bytes", line.len());
    let v: Value = serde_json::from_str(line.lines().last().unwrap()).unwrap();
    assert!(v["input"]["truncated"].as_u64().unwrap() > 2 << 20, "{v}");
    // Small inputs are logged whole.
    f.ok("eval", json!({"expr": "1"}));
    assert_eq!(f.log_lines().last().unwrap()["input"], json!({"expr": "1"}));
}

#[test]
fn specs_are_checked_on_define_and_update() {
    let f = fx();
    f.ok("define", json!({"source": "(data (List a) (Nil) (Cons a (List a)))
(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
(def rev-ref (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (append (rev-ref r) (Cons x (Nil)))))))"}));
    let v = f.ok("define", json!({"source": "(spec rev : (forall (a) (-> (List a) (List a))) (prop matches (fn (xs) (eq (rev xs) (rev-ref xs)))))"}));
    assert_eq!(v["items"][0]["kind"], "spec");
    assert_eq!(v["checks"][0]["status"], "unimplemented");
    let v = f.ok("define", json!({"source": "(def rev (fn (xs) xs))"}));
    assert_eq!(v["checks"][0]["property"], "rev/matches");
    assert_eq!(v["checks"][0]["status"], "failed");
    assert!(
        v["checks"][0]["counterexample"][0]
            .as_str()
            .unwrap()
            .starts_with("(Cons")
    );
    let todo = f.ok("todo", json!({}));
    assert!(todo["items"].as_array().unwrap().iter().any(|t| t["name"] == "rev"
        && t["reason"].as_str().unwrap().starts_with("spec.failed")));
    let v = f.ok(
        "update",
        json!({"name": "rev", "source": "(def rev (fn (xs) (rev-ref xs)))"}),
    );
    assert_eq!(v["checks"][0]["status"], "passed");
    assert_eq!(f.ok("todo", json!({}))["items"], json!([]));
    let v = f.ok("check", json!({}));
    assert_eq!(v["summary"]["passed"], 1);
    assert_eq!(v["summary"]["failed"], json!([]));
    let v = f.ok("check", json!({"name": "rev", "trials": 10, "seed": "7"}));
    assert_eq!(v["checks"][0]["seed"], "7");
    let again = f.ok("check", json!({"name": "rev", "seed": 7}));
    assert_eq!(again["checks"][0]["seed"], "7");
    // A seed above 2^53 round-trips: results give it as a string, which `check` accepts.
    let big = "18446744073709551557";
    let v = f.ok("check", json!({"name": "rev", "trials": 5, "seed": big}));
    assert_eq!(v["checks"][0]["seed"], big);
    let s = v["checks"][0]["seed"].clone();
    assert_eq!(
        f.ok("check", json!({"name": "rev", "trials": 5, "seed": s}))["checks"][0]["seed"],
        big
    );
    f.ok("check", json!({"seed": "random"}));
    assert_eq!(f.err("check", json!({"name": "nope"})), "store.not_found");
    assert!(
        f.err("check", json!({"seed": "x"}))
            .contains("mcp.bad_params")
    );
    let v = f.ok("view", json!({"name": "rev"}));
    assert!(
        v["spec"]["source"]
            .as_str()
            .unwrap()
            .starts_with("(spec rev")
    );
    assert_eq!(v["spec"]["checks"][0]["status"], "passed");
    assert!(
        f.ok("view", json!({"name": "rev-ref"}))
            .get("spec")
            .is_none()
    );
    let v = f.ok("define", json!({"source": "(def unrelated (fn (x) x))"}));
    assert_eq!(v["checks"], json!([]));
}

#[test]
fn reverting_to_a_known_bad_version_reports_the_failure() {
    let f = fx();
    f.ok("define", json!({"source": "(def f (fn (n) n))\n(spec f : (-> Int Int) (prop pos (fn (n) (eq (f n) (+ n 0)))) (prop one (fn () (eq (f 1) 1))))"}));
    let bad = "(def f (fn (n) 0))";
    let v = f.ok("update", json!({"name": "f", "source": bad}));
    assert_eq!(v["checks"][0]["status"], "failed");
    let v = f.ok(
        "update",
        json!({"name": "f", "source": "(def f (fn (n) n))"}),
    );
    assert_eq!(v["checks"].as_array().unwrap().len(), 2, "{v}");
    assert_eq!(v["checks"][0]["status"], "passed");
    // Back to the version that failed: its cached failures are reported, not omitted.
    let v = f.ok("update", json!({"name": "f", "source": bad}));
    let checks = v["checks"].as_array().unwrap();
    assert_eq!(checks.len(), 2, "{v}");
    assert!(checks.iter().all(|c| c["status"] == "failed"), "{v}");
    // A define reports what it defined, and nothing cached for other names.
    let v = f.ok("define", json!({"source": "(law l (fn (n) (eq n n)))"}));
    assert_eq!(v["checks"][0]["property"], "l");
    let v = f.ok("define", json!({"source": "(def unrelated (fn (x) x))"}));
    assert_eq!(v["checks"], json!([]));
}

#[test]
fn unimplemented_specs_are_reported_only_where_touched() {
    let f = fx();
    let v = f.ok(
        "define",
        json!({"source": "(spec g : (-> Int Int) (prop p (fn (n) (eq (g n) n))))"}),
    );
    assert_eq!(v["checks"][0]["status"], "unimplemented");
    let v = f.ok("define", json!({"source": "(def unrelated (fn (x) x))"}));
    assert_eq!(v["checks"], json!([]), "{v}");
    let v = f.ok(
        "update",
        json!({"name": "unrelated", "source": "(def unrelated (fn (x) (+ x 0)))"}),
    );
    assert_eq!(v["checks"], json!([]), "{v}");
    // Touching the target (here, defining it wrongly) reports its spec.
    let v = f.ok("define", json!({"source": "(def g (fn (n) true))"}));
    assert_eq!(v["checks"][0]["status"], "type_mismatch", "{v}");
    assert!(
        f.ok("todo", json!({}))["items"]
            .as_array()
            .unwrap()
            .iter()
            .any(|t| t["name"] == "g")
    );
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
    assert_eq!(ns["name"], "length");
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

    // A unique short name resolves, here to a std definition; the reply names it in full.
    let ns = f.ok("notes", json!({"name": "http.http-serve"}));
    assert_eq!(ns["name"], "lib.std.http.http-serve");
    assert!(ns["notes"].is_array(), "{ns}");
    f.ok("define", json!({"source": "(namespace a)\n(def twin 1)"}));
    f.ok("define", json!({"source": "(namespace b)\n(def twin 2)"}));
    assert_eq!(f.err("notes", json!({"name": "twin"})), "store.ambiguous");
}

const SORT: &str = "(def insert (fn (x xs) (match xs ((Nil) (Cons x (Nil))) ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (insert x r)))))))
(def sort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (insert x (sort r))))))
(def sorted? (fn (xs) (match xs ((Nil) true) ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (<= x y) (sorted? r) false)))))))
(spec sort : (-> (List Int) (List Int)) (prop sorted (fn (xs) (sorted? (sort xs)))))";

#[test]
fn check_reports_adequacy() {
    let f = fx();
    f.call(
        "define",
        json!({ "source": format!("{LIST}\n{LENGTH}\n{SORT}") }),
    )
    .unwrap();
    let r = f
        .call("check", json!({ "name": "sort", "adequacy": true }))
        .unwrap();
    let a = &r["adequacy"];
    assert_eq!(a["score"], json!({ "killed": 1, "run": 2 }), "{r}");
    assert_eq!(a["survived"][0]["operator"], "arm.body");
    assert!(a.get("warning").is_none(), "{r}");
    // No mutant ran: the warning is coded, like the CLI's `warning adequacy.no_mutants_ran:`
    // line.
    f.call(
        "define",
        json!({ "source": "(def same (fn (x) x))\n(spec same : (-> Int Int) (prop p (fn (x) (eq (same x) x))))" }),
    )
    .unwrap();
    let r = f
        .call("check", json!({ "name": "same", "adequacy": true }))
        .unwrap();
    let w = &r["adequacy"]["warning"];
    assert_eq!(w["code"], "adequacy.no_mutants_ran", "{r}");
    assert!(
        w["message"].as_str().unwrap().contains("nothing to mutate"),
        "{r}"
    );
    let ds = f.call("check", json!({ "adequacy": true })).unwrap_err();
    assert_eq!(ds[0].code, "mcp.bad_params");
    // Mutants update refused, and ones that left the law's path in todo, are counted with a
    // hint; neither field is there when its count is 0.
    assert_eq!(a["unapplied"], 5, "{a}");
    assert_eq!(a["dropped"], 5, "{a}");
    assert!(a.get("stuck_in_todo").is_none(), "{a}");
    assert!(r["adequacy"].get("unapplied").is_none(), "{r}");
    f.call(
        "define",
        json!({ "source": "(def tag : (-> Char Int (Pair Char Int)) (fn (c n) (Pair c (+ n 1))))
(def bump (fn (x) (match (tag #\\a x) ((Pair _ m) m))))
(law bump-adds (fn (x) (eq (bump x) (+ x 1))))
(def tag2 (fn (c n) (Pair c (+ n 1))))
(def bump2 (fn (x) (match (tag2 #\\a x) ((Pair _ m) m))))
(law bump2-adds (fn (x) (eq (bump2 x) (+ x 1))))" }),
    )
    .unwrap();
    let r = f
        .call(
            "check",
            json!({ "name": "bump-adds", "target": "tag", "adequacy": true }),
        )
        .unwrap();
    assert!(r["adequacy"]["unapplied"].as_u64().unwrap() >= 1, "{r}");
    assert!(r["adequacy"].get("stuck_in_todo").is_none(), "{r}");
    let r = f
        .call(
            "check",
            json!({ "name": "bump2-adds", "target": "tag2", "adequacy": true }),
        )
        .unwrap();
    let s = &r["adequacy"]["stuck_in_todo"];
    assert_eq!(s["code"], "adequacy.stuck_in_todo", "{r}");
    assert!(s["count"].as_u64().unwrap() >= 1, "{r}");
    assert_eq!(s["hint"], alang_check::adequacy::STUCK_IN_TODO_HINT, "{r}");
}

#[test]
fn checks_carry_warnings_and_locks_show_in_view() {
    let f = fx();
    let r = f
        .call(
            "define",
            json!({ "source": format!("{LIST}\n{LENGTH}\n{SORT}\n\
            (spec length : (-> (List Int) Int) (prop vac (fn (xs) true)))") }),
        )
        .unwrap();
    let vac = r["checks"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["property"] == "length/vac")
        .unwrap()
        .clone();
    assert_eq!(vac["warnings"][0]["code"], "check.vacuous", "{r}");
    assert_eq!(vac["drifted"], false);
    f.w.call_blocking(|st| {
        st.cb.lock("sort").map_err(|d| vec![d])?;
        Ok(json!(null))
    })
    .unwrap();
    let v = f.call("view", json!({ "name": "sort" })).unwrap();
    assert_eq!(v["spec"]["locks"][0]["property"], "sort/sorted", "{v}");
    assert_eq!(v["spec"]["locks"][0]["state"], "locked");
    let v = f.call("view", json!({ "name": "sort/sorted" })).unwrap();
    assert_eq!(v["lock"]["state"], "locked", "{v}");
    // The agent cannot change it.
    let ds = f
        .call(
            "update",
            json!({ "name": "sort", "source": "(spec sort : (-> (List Int) (List Int)) (prop sorted (fn (xs) true)))" }),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "spec.locked");
}

#[test]
fn a_refines_law_is_viewed_checked_and_refused_when_locked() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": format!("{LIST}\n(def isort (fn (xs) xs))\n(def fsort (fn (xs) xs))")}),
    );
    let r = f.ok("define", json!({"source": "(refines agree fsort isort)"}));
    assert_eq!(r["checks"][0]["status"], json!("passed"), "{r}");
    let v = f.ok("view", json!({"name": "agree"}));
    assert_eq!(v["source"], json!("(refines agree fsort isort)"));
    assert_eq!(v["checks"][0]["status"], json!("passed"), "{v}");
    f.w.call_blocking(|st| {
        st.cb.lock("agree").map_err(|d| vec![d])?;
        Ok(json!(null))
    })
    .unwrap();
    assert_eq!(
        f.err(
            "update",
            json!({"name": "agree", "source": "(refines agree isort fsort)"})
        ),
        "spec.locked"
    );
}

#[test]
fn there_is_no_lock_tool() {
    assert!(
        !tools::TOOLS
            .iter()
            .any(|t| t.contains("lock") || t.contains("approve")),
        "{:?}",
        tools::TOOLS
    );
    let schemas = [
        rmcp::schemars::schema_for!(tools::DefineParams),
        rmcp::schemars::schema_for!(tools::UpdateParams),
        rmcp::schemars::schema_for!(tools::CheckParams),
        rmcp::schemars::schema_for!(tools::NameParams),
        rmcp::schemars::schema_for!(tools::RenameParams),
        rmcp::schemars::schema_for!(tools::NoteAddParams),
        rmcp::schemars::schema_for!(tools::NoteEditParams),
        rmcp::schemars::schema_for!(tools::NoteDeleteParams),
    ];
    for s in schemas {
        let text = serde_json::to_string(&s).unwrap();
        for bad in ["lock", "approve", "force"] {
            assert!(!text.contains(&format!("\"{bad}\"")), "{bad} in {text}");
        }
    }
}

#[test]
fn drift_shows_over_mcp_and_adequacy_errors_are_coded() {
    let f = fx();
    f.ok(
        "define",
        json!({ "source": format!("{LIST}\n{LENGTH}\n{SORT}\n(law comm (fn (a b) (eq (+ a b) (+ b a))))") }),
    );
    f.w.call_blocking(|st| {
        st.cb.lock("sort").map_err(|d| vec![d])?;
        st.cb.lock("comm").map_err(|d| vec![d])?;
        Ok(json!(null))
    })
    .unwrap();
    let before = f.ok("view", json!({ "name": "sort/sorted" }));
    assert_eq!(before["lock"]["state"], "locked", "{before}");
    // A helper changes (same type, different body), so the locked row drifts.
    let u = f.ok(
        "update",
        json!({ "name": "sorted?", "source": "(def sorted? (fn (xs) (match xs ((Nil) true) ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (> x y) false (sorted? r))))))))" }),
    );
    let c = u["checks"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["property"] == "sort/sorted")
        .unwrap_or_else(|| panic!("{u}"));
    assert_eq!(c["drifted"], true, "{u}");
    let r = f.ok("check", json!({ "name": "sort", "seed": 1 }));
    assert!(
        !r["summary"]["drifted"].as_array().unwrap().is_empty(),
        "{r}"
    );
    let v = f.ok("view", json!({ "name": "sort/sorted" }));
    assert_eq!(v["lock"]["state"], "drifted", "{v}");
    assert!(!v["lock"]["moved_helpers"].as_array().unwrap().is_empty());
    // A helper drifted, not the row: the approved text is the recorded one, unchanged.
    assert_eq!(
        v["lock"]["approved_source"], before["lock"]["approved_source"],
        "{v}"
    );
    let l = f.ok("view", json!({ "name": "comm" }));
    assert_eq!(l["lock"]["state"], "locked", "{l}");

    // Adequacy errors.
    assert_eq!(
        f.err("check", json!({ "name": "nope", "adequacy": true })),
        "store.not_found"
    );
    assert_eq!(
        f.err("check", json!({ "name": "comm", "adequacy": true })),
        "check.no_target"
    );
    assert_eq!(
        f.err(
            "check",
            json!({ "name": "comm", "adequacy": true, "target": "nope" })
        ),
        "check.no_target"
    );
    assert_eq!(
        f.err("check", json!({ "name": "sort", "target": "insert" })),
        "mcp.bad_params"
    );
    // A subject in todo: change a helper's type so `sort` stops fitting.
    let u = f.ok(
        "update",
        json!({ "name": "insert", "source": "(def insert (fn (x xs) 0))" }),
    );
    assert!(!u["todo"].as_array().unwrap().is_empty(), "{u}");
    assert_eq!(
        f.err("check", json!({ "name": "sort", "adequacy": true })),
        "check.needs_work"
    );
}

#[test]
fn typeof_resolves_namespaced_names() {
    let f = fx();
    f.ok("define", json!({"source": "(namespace geo)\n(def one 1)"}));
    assert_eq!(
        f.ok("typeof", json!({"expr": "(use geo) one"})),
        json!({"type": "Int"})
    );
}

#[test]
fn rename_takes_the_kind_from_the_last_segment_and_moves_namespaces() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(namespace geo)\n(data Shape (Circle Float))\n(def r 1)"}),
    );
    f.ok("rename", json!({"old": "geo.Shape", "new": "geo.Figure"}));
    assert_eq!(
        f.ok("rename_namespace", json!({"old": "geo", "new": "shapes"})),
        json!({"moved": [
            {"kind": "data", "old": "geo.Figure", "new": "shapes.Figure"},
            {"kind": "term", "old": "geo.r", "new": "shapes.r"},
        ]})
    );
}

#[test]
fn rename_namespace_of_an_unknown_namespace_is_not_found() {
    let f = fx();
    assert_eq!(
        f.err("rename_namespace", json!({"old": "nowhere", "new": "x"})),
        "store.not_found"
    );
}

#[test]
fn exhaustive_checks_and_evidence() {
    let f = fx();
    let v = f.ok(
        "define",
        json!({"source": "(law and-commutes (fn (a b) (eq (if a b false) (if b a false))))
(law small (fn (n) (< n 3)))
(law adds-zero (fn (n) (eq (+ n 0) n)))
(def neg (fn (b) (not b)))
(spec neg : (-> Bool Bool) (prop flips (fn (b) (not (eq (neg b) b)))))"}),
    );
    let entry = |v: &Value, name: &str| {
        v["checks"]
            .as_array()
            .unwrap()
            .iter()
            .find(|c| c["property"] == name)
            .unwrap()
            .clone()
    };
    let and = entry(&v, "and-commutes");
    assert_eq!(
        (
            and["evidence"].clone(),
            and["bound"].clone(),
            and["complete"].clone()
        ),
        (json!("sampled"), json!(null), json!(false))
    );
    let v = f.ok("check", json!({"name": "and-commutes", "exhaustive": true}));
    let and = entry(&v, "and-commutes");
    assert_eq!(
        (
            and["evidence"].clone(),
            and["bound"].clone(),
            and["complete"].clone()
        ),
        (json!("exhaustive"), json!(0), json!(true))
    );
    assert_eq!(and["seed"], "0");
    // An infinite input type deepens until its time runs out.
    f.w.call_blocking(|st| {
        st.check_time = Some(std::time::Duration::from_secs(1));
        Ok(Value::Null)
    })
    .unwrap();
    let v = f.ok("check", json!({"name": "adds-zero", "exhaustive": true}));
    let az = entry(&v, "adds-zero");
    assert_eq!(
        (az["evidence"].clone(), az["complete"].clone()),
        (json!("exhaustive"), json!(false))
    );
    assert!(az["bound"].as_u64().unwrap() >= 1, "{az}");
    // `ls` and `view` show the strongest cached evidence.
    let items = f.ok("ls", json!({}))["items"].as_array().unwrap().clone();
    let check_of = |name: &str| items.iter().find(|i| i["name"] == name).unwrap()["check"].clone();
    assert_eq!(check_of("and-commutes"), "passed (exhaustive, complete)");
    assert!(
        check_of("adds-zero")
            .as_str()
            .unwrap()
            .starts_with("passed (exhaustive ≤")
    );
    assert_eq!(check_of("small"), "failed");
    // A spec row (`target/prop`) too.
    assert_eq!(check_of("neg/flips"), "passed (sampled, 100 trials)");
    let v = f.ok("view", json!({"name": "and-commutes"}));
    assert_eq!(v["checks"][0]["evidence"], "exhaustive");
    // Adequacy runs its own sampled checks; `exhaustive` does not apply to it.
    assert_eq!(
        f.err(
            "check",
            json!({"name": "small", "adequacy": true, "exhaustive": true})
        ),
        "mcp.bad_params"
    );
    // Ordinary names have no `check`.
    f.ok("define", json!({"source": "(def id (fn (x) x))"}));
    let items = f.ok("ls", json!({"prefix": "id"}))["items"].clone();
    assert!(items[0].get("check").is_none(), "{items}");
}

#[test]
fn define_reports_refines_mappings() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": format!("{LIST}
(def isort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons x r)))))
(data Bag (Bag (List Int)))
(def unbag (fn (b) (match b ((Bag xs) xs))))
(def bag-sort (fn (b) (match b ((Bag xs) (Bag xs)))))")}),
    );
    let r = f.ok(
        "define",
        json!({"source": "(refines bagged bag-sort isort via unbag)"}),
    );
    assert_eq!(
        r["refines"],
        json!([{"law": "bagged", "mapped": ["argument 1", "result"]}])
    );
    assert_eq!(r["items"][0]["kind"], json!("law"));
    let r = f.ok("define", json!({"source": "(def other 1)"}));
    assert!(r.get("refines").is_none(), "{r}");
    let r = f.ok(
        "update",
        json!({"name": "bagged", "source": "(refines bagged bag-sort bag-sort)"}),
    );
    assert_eq!(r["refines"], json!([{"law": "bagged", "mapped": []}]));
}

/// Packs `src` (in namespace `geo`) as version `version` of the bundle `geo`, written to `dir`.
fn geo_bundle(src: &str, version: &str, dir: &std::path::Path) {
    let mut dev = alang_store::Codebase::open_in_memory().unwrap();
    dev.define(&format!("(namespace geo)\n{src}")).unwrap();
    let b = dev.pack("geo", None, Some(version)).unwrap();
    alang_mcp::tree::write_bundle(&b, dir).unwrap();
}

#[test]
fn library_tools() {
    let f = fx();
    geo_bundle(
        "(def area (fn (r) (*. r r)))",
        "1",
        &f.dir.path().join("geo1"),
    );
    // A relative bundle path is read from the codebase's directory and recorded in full.
    let r = f.ok("lib_install", json!({"bundle": "geo1"}));
    assert_eq!(r["installed"][0]["mount"], "lib.geo", "{r}");
    assert_eq!(r["installed"][0]["name"], "geo");
    assert_eq!(r["installed"][0]["version"], "1");
    assert_eq!(r["cleared"], json!([]), "{r}");
    assert_eq!(r["todo"], json!([]), "{r}");
    let source = r["installed"][0]["source"].as_str().unwrap();
    assert!(std::path::Path::new(source).is_absolute(), "{source}");
    assert!(source.ends_with("geo1"), "{source}");
    assert_eq!(
        std::path::Path::new(source).canonicalize().unwrap(),
        f.dir.path().join("geo1").canonicalize().unwrap()
    );
    f.ok("define", json!({"source": "(def big (area 3.0))"}));
    // ls hides libraries unless asked.
    let ls = f.ok("ls", json!({}));
    assert!(!ls.to_string().contains("lib.geo.area"), "{ls}");
    assert!(names(&ls["items"]).contains(&"big".to_string()), "{ls}");
    // A broad listing counts each library namespace instead (DX1 §4).
    let ls = f.ok("ls", json!({"include_libs": true}));
    assert!(
        ls["namespaces"]
            .as_array()
            .unwrap()
            .contains(&json!({"name": "lib.geo", "items": 1})),
        "{ls}"
    );
    let ls = f.ok("ls", json!({"namespace": "lib.geo"}));
    assert_eq!(names(&ls["items"]), vec!["lib.geo.area"], "{ls}");
    // find too.
    let found = f.ok("find", json!({"pattern": "(-> Float Float)"}));
    assert!(!found.to_string().contains("lib.geo.area"), "{found}");
    let found = f.ok(
        "find",
        json!({"pattern": "(-> Float Float)", "include_libs": true}),
    );
    assert!(found.to_string().contains("lib.geo.area"), "{found}");
    let found = f.ok(
        "find",
        json!({"pattern": "(-> Float Float)", "namespace": "lib.geo"}),
    );
    assert_eq!(names(&found["items"]), vec!["lib.geo.area"], "{found}");
    // Read-only.
    assert_eq!(
        f.err(
            "update",
            json!({"name": "lib.geo.area", "source": "(def area (fn (r) r))"})
        ),
        "lib.read_only"
    );
    // Upgrade (dry run first).
    geo_bundle(
        "(def area (fn (r) (*. 2.0 (*. r r))))",
        "2",
        &f.dir.path().join("geo2"),
    );
    let u = f.ok(
        "lib_upgrade",
        json!({"mount": "lib.geo", "bundle": "geo2", "dry_run": true}),
    );
    assert_eq!(u["changed"][0]["name"], "lib.geo.area", "{u}");
    assert_eq!(u["cleared"], json!([]), "{u}");
    assert_eq!(f.ok("libs", json!({}))["libs"][0]["version"], "1");
    f.ok("lib_upgrade", json!({"mount": "lib.geo", "bundle": "geo2"}));
    let libs = f.ok("libs", json!({}));
    assert_eq!(libs["libs"][0]["version"], "2", "{libs}");
    // The upgrade replaced the row (the other one is the std every new image has).
    let mounts = |libs: &Value| -> Vec<String> {
        libs["libs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|l| l["mount"].as_str().unwrap().to_string())
            .collect()
    };
    assert_eq!(mounts(&libs), vec!["lib.geo", "lib.std"], "{libs}");
    assert_eq!(f.ok("eval", json!({"expr": "big"}))["value"], "18.0");
    // A bundle of another library is not an upgrade.
    assert_eq!(
        f.err("lib_upgrade", json!({"mount": "lib.std", "bundle": "geo2"})),
        "lib.different_library"
    );
    // Remove needs force while `big` uses it.
    assert_eq!(
        f.err("lib_remove", json!({"mount": "lib.geo"})),
        "lib.in_use"
    );
    let r = f.ok("lib_remove", json!({"mount": "lib.geo", "force": true}));
    assert_eq!(r["removed"], 1, "{r}");
    assert_eq!(r["todo"][0]["name"], "big", "{r}");
    let reason = r["todo"][0]["reason"].as_str().unwrap();
    assert!(reason.starts_with("lib.removed: "), "{reason}");
    assert_eq!(mounts(&f.ok("libs", json!({}))), vec!["lib.std"]);
    // Installing it again brings `area` back, and `big` checks again (F2).
    let r = f.ok("lib_install", json!({"bundle": "geo2"}));
    assert_eq!(
        r["cleared"],
        json!([{"kind": "term", "name": "big"}]),
        "{r}"
    );
    assert_eq!(r["todo"], json!([]), "{r}");
    assert_eq!(f.ok("todo", json!({}))["items"], json!([]));
    assert_eq!(f.ok("eval", json!({"expr": "big"}))["value"], "18.0");
    // A missing bundle is `lib.bad_bundle`.
    assert_eq!(
        f.err("lib_install", json!({"bundle": "nowhere"})),
        "lib.bad_bundle"
    );
}

#[test]
fn a_new_image_has_the_std_library() {
    let f = fx();
    let libs = f.ok("libs", json!({}));
    assert_eq!(libs["libs"].as_array().unwrap().len(), 1, "{libs}");
    assert_eq!(libs["libs"][0]["mount"], "lib.std", "{libs}");
    assert_eq!(libs["libs"][0]["name"], "std", "{libs}");
    assert_eq!(libs["libs"][0]["source"], "builtin", "{libs}");
    assert_eq!(
        f.ok("eval", json!({"expr": "version"}))["value"],
        "\"0.13.1\""
    );
    // `builtin` is the embedded std; installing it over the existing one is refused.
    assert_eq!(
        f.err("lib_install", json!({"bundle": "builtin"})),
        "lib.mount_taken"
    );
    // Upgrading to it again changes nothing.
    let u = f.ok(
        "lib_upgrade",
        json!({"mount": "lib.std", "bundle": "builtin"}),
    );
    assert_eq!(u["changed"], json!([]), "{u}");
    assert_eq!(u["todo"], json!([]), "{u}");
    // Reopening an existing image does not install it again.
    let path = f.dir.path().join("code.db");
    f.ok("lib_remove", json!({"mount": "lib.std"}));
    let w = Worker::open(path).unwrap();
    let libs = w
        .call_blocking(|st| tools::dispatch(st, "libs", json!({})))
        .unwrap();
    assert_eq!(libs["libs"], json!([]), "{libs}");
}

#[test]
fn library_parameters_are_documented() {
    let cases = [
        (
            serde_json::to_value(rmcp::schemars::schema_for!(tools::LsParams)).unwrap(),
            vec!["prefix", "namespace", "include_libs"],
        ),
        (
            serde_json::to_value(rmcp::schemars::schema_for!(tools::FindParams)).unwrap(),
            vec!["pattern", "docs", "namespace", "include_libs"],
        ),
        (
            serde_json::to_value(rmcp::schemars::schema_for!(tools::LibInstallParams)).unwrap(),
            vec!["bundle", "as"],
        ),
        (
            serde_json::to_value(rmcp::schemars::schema_for!(tools::LibUpgradeParams)).unwrap(),
            vec!["mount", "bundle", "dry_run"],
        ),
        (
            serde_json::to_value(rmcp::schemars::schema_for!(tools::LibRemoveParams)).unwrap(),
            vec!["mount", "force"],
        ),
    ];
    for (s, fields) in cases {
        for field in fields {
            assert!(
                s["properties"][field]["description"].is_string(),
                "{field}: {s}"
            );
        }
    }
}

/// `assumptions` without std's own claims (`lib.std.…`, listed too), which these tests are
/// not about.
fn own_assumptions(f: &Fx) -> Value {
    let mut a = f.ok("assumptions", json!({}));
    let rows = a["assumptions"].as_array_mut().unwrap();
    assert!(
        rows.iter().any(|r| r["name"] == "lib.std.list.range"),
        "{rows:?}"
    );
    rows.retain(|r| !r["name"].as_str().unwrap().starts_with("lib."));
    a
}

const DOWN: &str = "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))";

#[test]
fn assumptions_and_unassume_round_trip() {
    let f = fx();
    f.ok("define", json!({ "source": DOWN }));
    let ty = |f: &Fx| f.ok("typeof", json!({ "expr": "down" }))["type"].clone();
    assert_eq!(ty(&f), json!("(-> Int (! [div] Int))"));
    let d = f.ok("define", json!({ "source": "(assume-total down)" }));
    assert_eq!(d["items"][0]["kind"], "assumption", "{d}");
    assert_eq!(ty(&f), json!("(-> Int Int)"));
    assert_eq!(
        own_assumptions(&f),
        json!({"assumptions": [{"name": "down", "stale": false, "lock": null}]})
    );
    // `update` re-affirms it.
    f.ok(
        "update",
        json!({ "name": "down", "source": "(assume-total down)" }),
    );
    let u = f.ok("unassume", json!({ "name": "down" }));
    assert_eq!(u, json!({"moved": [], "todo": []}));
    assert_eq!(ty(&f), json!("(-> Int (! [div] Int))"));
    assert_eq!(own_assumptions(&f), json!({"assumptions": []}));
    assert_eq!(
        f.err("unassume", json!({ "name": "down" })),
        "store.not_found"
    );
    assert_eq!(f.err("unassume", json!({})), "mcp.bad_params");
}

#[test]
fn a_stale_or_locked_assumption_is_listed_so() {
    let f = fx();
    f.ok(
        "define",
        json!({ "source": format!("{DOWN}\n(def use (fn (n) (+ 1 (down n))))") }),
    );
    f.ok("define", json!({ "source": "(assume-total down)" }));
    f.w.call_blocking(|st| {
        st.cb.lock("down").map_err(|d| vec![d])?;
        Ok(json!(null))
    })
    .unwrap();
    assert_eq!(
        own_assumptions(&f),
        json!({"assumptions": [{"name": "down", "stale": false, "lock": "locked"}]})
    );
    // The assumption is an item of its own; viewing it shows its lock.
    let ls = f.ok("ls", json!({}));
    let item = ls["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|i| i["kind"] == "assumption")
        .unwrap_or_else(|| panic!("{ls}"))
        .clone();
    let v = f.ok("view", json!({ "name": item["hash"] }));
    assert_eq!(v["item"]["kind"], "assumption", "{v}");
    assert_eq!(v["lock"]["state"], "locked", "{v}");
    assert_eq!(f.err("unassume", json!({ "name": "down" })), "spec.locked");
    // A new body makes the claim stale.
    f.ok(
        "update",
        json!({ "name": "down", "source": "(def down (fn (n) (if (<= n 1) 0 (down (- n 1)))))" }),
    );
    let a = own_assumptions(&f);
    assert_eq!(a["assumptions"][0]["stale"], true, "{a}");
}

#[test]
fn an_io_law_is_refused_and_an_effectful_implementation_reports_effectful() {
    let f = fx();
    assert_eq!(
        f.err(
            "define",
            json!({ "source": "(law loud (fn (x) (let ((u (println \"hi\"))) (eq x x))))" })
        ),
        "spec.effectful_property"
    );
    let r = f.ok(
        "define",
        json!({ "source": "(spec f : (-> Int Int) (prop same (fn (x) (eq (f x) (f x)))))\n\
                           (def f (fn (x) (let ((u (println \"f\"))) x)))" }),
    );
    let c = r["checks"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["property"] == "f/same")
        .unwrap_or_else(|| panic!("{r}"))
        .clone();
    assert_eq!(c["status"], "effectful", "{r}");
    let r = f.ok("check", json!({ "name": "f" }));
    assert_eq!(r["checks"][0]["status"], "effectful", "{r}");
    let t = f.ok("todo", json!({}));
    assert!(
        t["items"][0]["reason"]
            .as_str()
            .unwrap()
            .starts_with("spec.effectful_property"),
        "{t}"
    );
}

#[test]
fn view_shows_what_a_splice_definition_expands_to() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def two (quote 2))\n\
                          (def four (splice (quote (+ (splice two) (splice two)))))\n\
                          (def k : Int (splice (let ((u (println \"gen\"))) (quote 1))))\n\
                          (def plain (+ 1 2))"}),
    );
    let v = f.ok("view", json!({"name": "four"}));
    assert_eq!(v["expanded"], "(+ 2 2)", "{v}");
    assert!(v.get("expanded_error").is_none(), "{v}");

    // A new version of what the splice uses gives a new expansion: updating `two` gives `four`
    // a new hash.
    f.ok(
        "update",
        json!({"name": "two", "source": "(def two (quote 3))"}),
    );
    let v = f.ok("view", json!({"name": "four"}));
    assert_eq!(v["expanded"], "(+ 3 3)", "{v}");

    // A splice that can't be expanded shows why.
    let v = f.ok("view", json!({"name": "k"}));
    assert_eq!(v["expanded_error"]["code"], "splice.io", "{v}");
    assert!(
        v["expanded_error"]["message"]
            .as_str()
            .unwrap()
            .contains("io"),
        "{v}"
    );
    assert!(v.get("expanded").is_none(), "{v}");

    // A plain definition has neither.
    let v = f.ok("view", json!({"name": "plain"}));
    assert!(v.get("expanded").is_none(), "{v}");
    assert!(v.get("expanded_error").is_none(), "{v}");
}

/// `view`s `name` (filling the worker's expansion cache), then evals `expr` on the same worker
/// and on a fresh one over the same image: the cached expansion must give what expanding anew
/// gives, and `want`.
fn view_then_eval(source: &str, name: &str, expanded: &str, expr: &str, want: &str) {
    let f = fx();
    f.ok("define", json!({ "source": source }));
    let v = f.ok("view", json!({ "name": name }));
    assert_eq!(v["expanded"], expanded, "{v}");
    let cached = f.ok("eval", json!({ "expr": expr }));
    assert_eq!(cached["value"], want, "{cached}");
    let fresh = Worker::open(f.dir.path().join("code.db")).unwrap();
    let expr = expr.to_string();
    let anew = fresh
        .call_blocking(move |st| tools::dispatch(st, "eval", json!({ "expr": expr })))
        .unwrap_or_else(|ds| panic!("{ds:#?}"));
    assert_eq!(cached, anew);
}

#[test]
fn a_viewed_expansion_is_what_eval_runs() {
    view_then_eval(
        "(def two (quote 2))\n(def four (splice (quote (+ (splice two) (splice two)))))",
        "four",
        "(+ 2 2)",
        "(+ four 1)",
        "5",
    );
}

#[test]
fn a_viewed_expansion_in_a_group_is_what_eval_runs() {
    let src = "(def ev : (-> Int Int) (splice (quote (fn (n) (if (<= n 0) 1 (od (- n 1)))))))\n\
               (def od (fn (n) (if (<= n 0) 0 (ev (- n 1)))))";
    // `ev` and `od` are one group: one hash, two members.
    let f = fx();
    let items = f.ok("define", json!({ "source": src }))["items"].clone();
    assert_eq!(items[0]["hash"], items[1]["hash"], "{items}");
    drop(f);
    view_then_eval(
        src,
        "ev",
        // A generated binder prints with a fresh name.
        "(fn (v%1) (if (<= v%1 0) 1 (od (- v%1 1))))",
        "(+ (ev 4) (od 4))",
        "1",
    );
}

#[test]
fn a_viewed_expansion_in_a_namespace_is_what_eval_runs() {
    view_then_eval(
        "(namespace geo)\n(def one 1)\n(def two (quote 2))\n\
         (def four (splice (quote (+ one (splice two)))))",
        "geo.four",
        // The generated code names `one` in full.
        "(+ geo.one 2)",
        "(+ geo.four 1)",
        "4",
    );
}

const RACE: &str = "(def two (fn (u) (scope (fn (s) (let ((a (spawn (fn () (print \"a\")) s))
                                                    (b (spawn (fn () (print \"b\")) s)))
                                                unit)))))";

#[test]
fn eval_seeds_choose_interleavings_reproducibly() {
    let f = fx();
    f.ok("define", json!({"source": RACE}));
    let out =
        |seed: Value| f.ok("eval", json!({"expr": "(two unit)", "seed": seed}))["stdout"].clone();
    let seen: std::collections::BTreeSet<String> = (0..32)
        .map(|s| out(json!(s)).as_str().unwrap().to_string())
        .collect();
    assert_eq!(seen, ["ab".to_string(), "ba".to_string()].into());
    for s in [0, 7, 31] {
        assert_eq!(out(json!(s)), out(json!(s.to_string())));
    }
    let r = f.ok(
        "eval",
        json!({"expr": "(two unit)", "seed": "18446744073709551615"}),
    );
    assert_eq!(r["seed"], "18446744073709551615");
    let r = f.ok("eval", json!({"expr": "1", "seed": 3}));
    assert_eq!(r["seed"], "3");
    assert!(f.ok("eval", json!({"expr": "1"})).get("seed").is_none());
    for bad in [
        json!("random"),
        json!(-1),
        json!(1.5),
        json!("-1"),
        json!("18446744073709551616"),
        json!(true),
    ] {
        assert_eq!(
            f.err("eval", json!({"expr": "1", "seed": bad})),
            "mcp.bad_params",
            "{bad}"
        );
    }
}

#[test]
fn eval_clock_is_virtual_by_default_and_real_on_request() {
    let f = fx();
    let t = std::time::Instant::now();
    f.ok("eval", json!({"expr": "(sleep 60000)"}));
    assert!(t.elapsed() < std::time::Duration::from_secs(20));
    let t = std::time::Instant::now();
    f.ok("eval", json!({"expr": "(sleep 300)", "clock": "real"}));
    assert!(t.elapsed() >= std::time::Duration::from_millis(300));
    assert_eq!(
        f.err(
            "eval",
            json!({"expr": "(sleep 60000)", "clock": "real", "timeout_ms": 300})
        ),
        "eval.timeout"
    );
    assert_eq!(
        f.err("eval", json!({"expr": "1", "clock": "wall"})),
        "mcp.bad_params"
    );
}

#[test]
fn eval_clamps_its_limits_from_below() {
    let f = fx();
    f.ok("define", json!({"source": "(def spin (fn (n) (spin n)))"}));
    // `0` would be no budget at all; it is clamped to 1, which still runs out.
    assert_eq!(
        f.err("eval", json!({"expr": "(spin 0)", "max_steps": 0})),
        "eval.budget_exceeded"
    );
    assert_eq!(
        f.err(
            "eval",
            json!({"expr": "(sleep 1000)", "clock": "real", "timeout_ms": 0})
        ),
        "eval.timeout"
    );
}

#[test]
fn rename_moves_an_effect() {
    let f = fx();
    f.ok("define", json!({"source": "(effect Ask (ask : (-> Int)))"}));
    assert_eq!(
        f.ok("rename", json!({"old": "Ask", "new": "q.Ask"})),
        json!({})
    );
    let v = f.ok("view", json!({"name": "q.Ask"}));
    assert_eq!(v["item"]["kind"], "effect", "{v}");
    assert!(v["source"].as_str().unwrap().contains("(effect Ask"), "{v}");
    assert_eq!(f.err("view", json!({"name": "Ask"})), "store.not_found");
}

#[test]
fn a_locked_requires_row_shows_in_view() {
    let f = fx();
    f.call(
        "define",
        json!({ "source": format!("{LIST}\n{LENGTH}\n\
        (spec length : (-> (List Int) Int) (requires small (fn (xs) (< (length xs) 9))) \
        (prop nonneg (fn (xs) (>= (length xs) 0))))") }),
    )
    .unwrap();
    f.w.call_blocking(|st| {
        st.cb.lock("length/small").map_err(|d| vec![d])?;
        Ok(json!(null))
    })
    .unwrap();
    let v = f.call("view", json!({ "name": "length" })).unwrap();
    let locks = v["spec"]["locks"].as_array().unwrap();
    assert_eq!(locks.len(), 1, "{v}");
    assert_eq!(locks[0]["property"], "length/small", "{v}");
    assert_eq!(locks[0]["state"], "locked");
}

/// `length` with a requires row `small` and a property `nonneg` (V6 A16).
fn small_length() -> Fx {
    let f = fx();
    f.ok(
        "define",
        json!({ "source": format!("{LIST}\n{LENGTH}\n\
        (spec length : (-> (List Int) Int) (requires small (fn (xs) (< (length xs) 9))) \
        (prop nonneg (fn (xs) (>= (length xs) 0))))") }),
    );
    f
}

/// The one error of a failed call.
struct Error {
    code: String,
    message: String,
    hint: Option<String>,
}

fn one_error(r: Reply) -> Error {
    let ds = r.expect_err("expected an error");
    assert_eq!(ds.len(), 1, "{ds:#?}");
    let d = ds.into_iter().next().unwrap();
    Error {
        code: d.code,
        message: d.message,
        hint: d.hint,
    }
}

#[test]
fn checking_a_requires_row_says_it_is_a_precondition() {
    let f = small_length();
    for input in [
        json!({ "name": "length/small" }),
        json!({ "name": "length/small", "prove": true }),
        json!({ "name": "length/small", "adequacy": true }),
    ] {
        let d = one_error(f.call("check", input.clone()));
        assert_eq!(d.code, "check.not_a_property", "{input}: {}", d.message);
        assert!(d.message.contains("`length/small`"), "{}", d.message);
        assert!(d.message.contains("precondition"), "{}", d.message);
        assert!(d.message.contains("prove: true"), "{}", d.message);
        let hint = d.hint.as_deref().unwrap_or_default();
        assert!(hint.contains("`check length`"), "{hint}");
    }
    let d = one_error(f.call(
        "debug_start",
        json!({ "replay": { "property": "length/small" } }),
    ));
    assert_eq!(d.code, "check.not_a_property", "{}", d.message);
    // The spec's props still check, and an unknown row is still not found.
    assert_eq!(
        f.ok("check", json!({ "name": "length" }))["checks"][0]["status"],
        "passed"
    );
    assert_eq!(
        f.err("check", json!({ "name": "length/nope" })),
        "store.not_found"
    );
}

#[test]
fn ls_shows_a_requires_row_as_a_precondition() {
    let f = small_length();
    let v = f.ok("ls", json!({ "prefix": "length/" }));
    let items = v["items"].as_array().unwrap();
    let row = |n: &str| {
        items
            .iter()
            .find(|i| i["name"] == n)
            .unwrap_or_else(|| panic!("{v}"))
    };
    assert_eq!(row("length/small")["check"], "precondition", "{v}");
    assert!(
        row("length/nonneg")["check"]
            .as_str()
            .unwrap()
            .starts_with("passed"),
        "{v}"
    );
}

#[test]
fn a_spec_with_only_requires_rows_has_nothing_to_check() {
    let f = fx();
    f.ok(
        "define",
        json!({ "source": "(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))))" }),
    );
    let d = one_error(f.call("check", json!({ "name": "pred" })));
    assert_eq!(d.code, "store.not_found", "{}", d.message);
    assert!(d.message.contains("only requires rows"), "{}", d.message);
    let d = one_error(f.call("check", json!({ "name": "pred/pos" })));
    assert_eq!(d.code, "check.not_a_property", "{}", d.message);
    // No props to point at: the hint says to add one, not to check `pred`.
    let hint = d.hint.unwrap_or_default();
    assert!(
        hint.contains("(prop ") && !hint.contains("`check pred`"),
        "{hint}"
    );
}

#[test]
fn find_matches_names_with_a_bare_token() {
    let f = fx();
    f.ok(
        "define",
        json!({ "source": "(namespace geo)\n(def area-of (fn (x) x))\n(def perimeter (fn (x) x))" }),
    );
    let r = f.ok("find", json!({ "pattern": "area" }));
    assert_eq!(names(&r["items"]), ["geo.area-of"], "{r}");
    assert_eq!(r["items"][0]["matched"], "name");
}

#[test]
fn a_bare_type_name_finds_by_type_and_by_name() {
    let f = fx();
    f.ok(
        "define",
        json!({ "source": "(def zero 0)\n(def to-Int (fn (x) x))" }),
    );
    let r = f.ok("find", json!({ "pattern": "Int" }));
    // The type match first, then the name match.
    assert_eq!(names(&r["items"]), ["zero", "to-Int"], "{r}");
    assert!(r["items"][0].get("matched").is_none());
    assert_eq!(r["items"][1]["matched"], "name");
}

#[test]
fn a_parenthesised_pattern_is_a_type_search_only() {
    let f = fx();
    f.ok("define", json!({ "source": "(def inc (fn (x) (+ x 1)))" }));
    let r = f.ok("find", json!({ "pattern": "(-> Int Int)" }));
    assert_eq!(names(&r["items"]), ["inc"], "{r}");
    assert!(r["items"][0].get("matched").is_none(), "{r}");
    // Not a bare token, so it goes to the type parser, which refuses it.
    assert_eq!(
        f.err("find", json!({ "pattern": "foo bar" })),
        "parse.expected_one_type"
    );
}

#[test]
fn the_name_marker_lands_on_the_item_matched_by_name() {
    // `find Box` matches `make-Box` by type (and by name: it is listed once, unmarked), and
    // the data type and `make-Box`'s spec property by name only, each marked.
    let f = fx();
    f.ok(
        "define",
        json!({ "source": "(data Box (MkBox))\n(def make-Box (MkBox))\n(spec make-Box : Box (prop p (fn () true)))" }),
    );
    let r = f.ok("find", json!({ "pattern": "Box" }));
    let items: Vec<(&str, &str, Option<&str>)> = r["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|i| {
            (
                i["kind"].as_str().unwrap(),
                i["name"].as_str().unwrap(),
                i.get("matched").and_then(Value::as_str),
            )
        })
        .collect();
    assert_eq!(
        items,
        [
            ("term", "make-Box", None),
            ("data", "Box", Some("name")),
            ("spec", "make-Box/p", Some("name")),
        ],
        "{r}"
    );
}

#[test]
fn a_lib_prefix_includes_libraries() {
    let f = fx();
    let r = f.ok("ls", json!({ "prefix": "lib.std.map." }));
    assert!(
        names(&r["items"])
            .iter()
            .any(|n| n == "lib.std.map.map-put"),
        "{r}"
    );
    let r = f.ok("find", json!({ "pattern": "lib.std.map.map-p" }));
    assert!(
        names(&r["items"])
            .iter()
            .any(|n| n == "lib.std.map.map-put"),
        "{r}"
    );
    // Hidden without lib.: a plain token does not reach std.
    let r = f.ok("find", json!({ "pattern": "map-put" }));
    assert!(r["items"].as_array().unwrap().is_empty(), "{r}");
}

#[test]
fn a_capitalised_token_that_is_not_a_type_is_a_name_search() {
    let f = fx();
    f.ok(
        "define",
        json!({ "source": "(def zero 0)\n(def from-Intt (fn (x) x))" }),
    );
    // `Intt` is no type: no type matches and no error, only the name match.
    let r = f.ok("find", json!({ "pattern": "Intt" }));
    assert_eq!(names(&r["items"]), ["from-Intt"], "{r}");
    assert_eq!(r["items"][0]["matched"], "name");
    // `Pair` is a type, but not one without arguments: a name search too, which finds nothing.
    let r = f.ok("find", json!({ "pattern": "Pair" }));
    assert!(r["items"].as_array().unwrap().is_empty(), "{r}");
}

// The same effect as crates/alang-check/tests/conforms.rs STORE (V8).
const STORE: &str = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int)))\n\
  (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))\n\
  (law get-get (fn (k) (eq (get k) (get k)))))\n\
(data (List a) (Nil) (Cons a (List a)))\n\
(def lookup (fn (k xs) (match xs ((Nil) (None)) ((Cons (Pair j v) r) (if (eq j k) (Some v) (lookup k r))))))\n\
(def with-memory-store (fn (th) ((handle (th unit)\n\
   (put (k v resume) (fn (s) ((resume unit) (Cons (Pair k v) s))))\n\
   (get (k resume) (fn (s) ((resume (lookup k s)) s)))\n\
   (return (x) (fn (s) x))) (Nil))))\n\
(conforms with-memory-store Store)";

#[test]
fn view_of_an_effect_shows_its_laws_and_their_conformances() {
    let f = fx();
    f.ok("define", json!({ "source": STORE }));
    let v = f.ok("view", json!({ "name": "Store" }));
    let laws = v["laws"].as_array().unwrap();
    assert_eq!(names(&v["laws"]), ["get-get", "put-get"], "{v}");
    assert!(
        laws[1]["source"].as_str().unwrap().contains("(put k v)"),
        "{v}"
    );
    let c = &v["conformances"];
    assert_eq!(c.as_array().unwrap().len(), 2, "{v}");
    assert_eq!(c[0]["handler"], "with-memory-store", "{v}");
    assert_eq!(c[0]["law"], "get-get", "{v}");
    assert!(
        c[0]["status"].as_str().unwrap().starts_with("passed"),
        "{v}"
    );
    assert_eq!(c[1]["law"], "put-get", "{v}");
    // An effect law's own row views without checks: it never runs on its own.
    let v = f.ok("view", json!({ "name": "Store/put-get" }));
    assert!(v.get("checks").is_none(), "{v}");
    assert!(v["source"].as_str().unwrap().contains("(put k v)"), "{v}");
}

#[test]
fn view_of_a_handler_shows_what_it_conforms_to() {
    let f = fx();
    f.ok("define", json!({ "source": STORE }));
    let v = f.ok("view", json!({ "name": "with-memory-store" }));
    let c = &v["conforms"];
    assert_eq!(c.as_array().unwrap().len(), 2, "{v}");
    assert_eq!(c[0]["effect"], "Store", "{v}");
    assert_eq!(c[0]["law"], "get-get", "{v}");
    assert!(
        c[1]["status"].as_str().unwrap().starts_with("passed"),
        "{v}"
    );
    // A plain definition has neither.
    let v = f.ok("view", json!({ "name": "lookup" }));
    assert!(v.get("conforms").is_none(), "{v}");
    assert!(v.get("laws").is_none(), "{v}");
}

#[test]
fn ls_marks_effect_laws_and_shows_conformance_status() {
    let f = fx();
    f.ok("define", json!({ "source": STORE }));
    let r = f.ok("ls", json!({}));
    let item = |n: &str| {
        r["items"]
            .as_array()
            .unwrap()
            .iter()
            .find(|i| i["name"] == n)
            .unwrap_or_else(|| panic!("{n} missing: {r}"))
            .clone()
    };
    assert_eq!(item("Store/put-get")["check"], "effect law", "{r}");
    assert!(
        item("with-memory-store/put-get")["check"]
            .as_str()
            .unwrap()
            .starts_with("passed"),
        "{r}"
    );
}

/// D-1: a 1M-iteration loop (about 14M steps) runs under eval's default budget.
#[test]
fn a_million_iterations_fit_the_default_budget() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def spin (fn (n acc) (if (<= n 0) acc (spin (- n 1) (+ acc 1)))))"}),
    );
    let r = f.ok(
        "eval",
        json!({"expr": "(spin 1000000 0)", "timeout_ms": 60000}),
    );
    assert_eq!(r["value"], json!("1000000"));
}

/// R3.7: too many arguments to a known head says so.
#[test]
fn over_application_reports_the_arity() {
    let f = fx();
    f.ok("define", json!({"source": "(def add2 (fn (x y) (+ x y)))"}));
    let ds = f
        .call("typeof", json!({"expr": "(+ 1 2 3 4)"}))
        .unwrap_err();
    assert_eq!(ds[0].code, "type.arity");
    assert_eq!(ds[0].message, "`+` takes 2 arguments, got 4");
    let ds = f
        .call("typeof", json!({"expr": "(add2 1 2 3)"}))
        .unwrap_err();
    assert_eq!(
        (ds[0].code.as_str(), ds[0].message.as_str()),
        ("type.arity", "`add2` takes 2 arguments, got 3")
    );
    // Constructors keep their own code (Q3).
    assert_eq!(
        f.err("typeof", json!({"expr": "(Ok 1 2)"})),
        "type.ctor_arity"
    );
    // A local function value is not a known head: unchanged.
    assert_eq!(
        f.err(
            "typeof",
            json!({"expr": "(let ((g (fn (x) (+ x 1)))) (g 1 2))"})
        ),
        "type.not_a_function"
    );
    // An effect operation at the head is a known head too (Q3).
    f.ok(
        "define",
        json!({"source": "(effect Ask (ask : (-> Int Int)))"}),
    );
    let ds = f
        .call(
            "typeof",
            json!({"expr": "(handle (ask 1 2) (ask (n k) (k n)))"}),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "type.arity", "{ds:#?}");
    assert!(
        ds[0].message.ends_with("takes 1 argument, got 2"),
        "{}",
        ds[0].message
    );
}

/// D-2: a name from a failed define batch explains itself, until it is defined.
#[test]
fn a_failed_batch_explains_its_missing_names() {
    let f = fx();
    let ds = f
        .call(
            "define",
            json!({"source": "(def a1 (fn (x) x))\n(def kaboom (+ 1 \"x\"))"}),
        )
        .unwrap_err();
    let first = format!("{}: {}", ds[0].code, ds[0].message);
    let ds = f.call("eval", json!({"expr": "(a1 1)"})).unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_var");
    let hint = ds[0].hint.clone().unwrap_or_default();
    assert!(
        hint.starts_with(&format!("`a1` was in a define that failed: {first}")),
        "{hint}"
    );
    f.ok("define", json!({"source": "(def a1 (fn (x) x))"}));
    f.ok(
        "update",
        json!({"name": "a1", "source": "(def a1 (fn (x) (+ x 0)))"}),
    );
    let ds = f
        .call("typeof", json!({"expr": "(kaboom-not-there)"}))
        .unwrap_err();
    assert!(
        !ds[0]
            .hint
            .clone()
            .unwrap_or_default()
            .contains("define that failed")
    );
    // a1 is defined now: no unknown_var at all; kaboom is still remembered.
    let ds = f.call("typeof", json!({"expr": "kaboom"})).unwrap_err();
    assert!(
        ds[0]
            .hint
            .clone()
            .unwrap_or_default()
            .starts_with("`kaboom` was in a define that failed")
    );
}

/// D-2: names under a batch's `(namespace …)` match by their short name too.
#[test]
fn a_failed_namespaced_batch_explains_its_names() {
    let f = fx();
    f.call(
        "define",
        json!({"source": "(namespace geo)\n(def area 1)\n(def bad (+ 1 \"x\"))"}),
    )
    .unwrap_err();
    for expr in ["(area)", "(geo.area)"] {
        let ds = f.call("eval", json!({ "expr": expr })).unwrap_err();
        let hint = ds[0].hint.clone().unwrap_or_default();
        assert!(
            hint.contains("was in a define that failed"),
            "{expr}: {ds:#?}"
        );
    }
}

/// A1 T7 (R3.1, H-2): eval and typeof warn when they reach todo code; build refuses.
#[test]
fn stale_code_is_flagged() {
    let f = fx();
    f.ok(
        "define",
        json!({"source": "(def sp (fn (c) (< c 5)))\n(def words (fn (s) (if (sp s) 0 1)))\n(def main (fn () (println (show (words 3)))))"}),
    );
    // A type change to sp breaks words: words goes to todo, keeping its old version.
    let r = f.ok(
        "update",
        json!({"name": "sp", "source": "(def sp (fn (c) 0))"}),
    );
    assert!(
        r["todo"]
            .as_array()
            .unwrap()
            .iter()
            .any(|t| t["name"] == "words"),
        "{r}"
    );
    let t = f.ok("todo", json!({}));
    assert!(t.to_string().contains("words"), "{t}");
    let r = f.ok("eval", json!({"expr": "(words 3)"}));
    let notes = r["notes"].as_array().unwrap();
    let n = notes.iter().find(|n| n["code"] == "eval.stale").unwrap();
    assert!(
        n["message"]
            .as_str()
            .unwrap()
            .starts_with("`words` is in todo ("),
        "{n}"
    );
    assert!(
        n["message"]
            .as_str()
            .unwrap()
            .ends_with("this ran its version from before that change"),
        "{n}"
    );
    // A faulting eval carries the notes after its errors.
    let ds = f
        .call("eval", json!({"expr": "(do (words 3) (/ 1 0))"}))
        .unwrap_err();
    let codes: Vec<&str> = ds.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, ["eval.div_by_zero", "eval.stale"], "{ds:#?}");
    let r = f.ok("typeof", json!({"expr": "(words 3)"}));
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
            .ends_with("this typed its version from before that change"),
        "{n}"
    );
    // Not reaching todo code: no notes key.
    let r = f.ok("eval", json!({"expr": "(sp 1)"}));
    assert!(r.get("notes").is_none(), "{r}");
    let r = f.ok("typeof", json!({"expr": "(sp 1)"}));
    assert!(r.get("notes").is_none(), "{r}");
    assert_eq!(
        f.err("build", json!({"main": "main", "output": "a1-out"})),
        "build.stale"
    );
}

/// A1 T7: at most 20 `eval.stale` notes, then one counting the rest.
#[test]
fn stale_notes_are_capped() {
    let stale: Vec<alang_store::Stale> = (0..21)
        .map(|i| alang_store::Stale {
            kind: alang_store::Kind::Term,
            name: format!("n{i:02}"),
            reason: "type.mismatch: x".to_string(),
        })
        .collect();
    let notes = tools::stale_notes(&stale, "ran");
    assert_eq!(notes.len(), 21);
    assert!(notes.iter().all(|d| d.code == "eval.stale"));
    assert!(
        notes[19].message.starts_with("`n19` is in todo ("),
        "{:?}",
        notes[19]
    );
    assert_eq!(notes[20].message, "1 more name in todo is reached");
    let more: Vec<alang_store::Stale> = stale.iter().chain(&stale[..1]).cloned().collect();
    assert_eq!(
        tools::stale_notes(&more, "ran")[20].message,
        "2 more names in todo are reached"
    );
    assert_eq!(tools::stale_notes(&stale[..20], "ran").len(), 20);
}

/// R3.17 / H-4: results carry short hashes, prefixes work as input, full_hashes restores 64-hex.
#[test]
fn hashes_are_short_unless_asked() {
    let f = fx();
    let r = f.ok("define", json!({"source": format!("{LIST}\n{LENGTH}")}));
    let item = &r["items"][1];
    let short = item["hash"].as_str().unwrap().to_string();
    assert!((8..64).contains(&short.len()), "{item}");
    assert!(item.get("index").is_none(), "{item}");
    let full = f.ok("ls", json!({"full_hashes": true}));
    let len_item = full["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|i| i["name"] == "length")
        .unwrap()
        .clone();
    assert!(is_hex64(&len_item["hash"]), "{len_item}");
    assert!(len_item["hash"].as_str().unwrap().starts_with(&short));
    // Prefix input, bare and with #, for view and history.
    for q in [short.clone(), format!("#{short}")] {
        let v = f.ok("view", json!({"name": q}));
        assert_eq!(v["item"]["hash"], json!(short));
        let h = f.ok("history", json!({"name": q}));
        assert_eq!(h["entries"][0]["new"], json!(short), "{h}");
    }
    // update's moved: short old and new; history's too.
    let r = f.ok(
        "update",
        json!({"name": "length", "source": "(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ (length r) 1)))))"}),
    );
    let m = r["moved"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["name"] == "length")
        .unwrap()
        .clone();
    assert_eq!(m["old"], json!(short), "{m}");
    assert!(m["new"].as_str().unwrap().len() < 64, "{m}");
    let h = f.ok("history", json!({"name": "length"}));
    assert_eq!(h["entries"][1]["new"], m["new"], "{h}");
    // The old version has no current name: no history.
    assert_eq!(f.err("history", json!({"name": short})), "store.not_found");
    // A note's `at` is short too.
    f.ok("note_add", json!({"name": "length", "text": "counts"}));
    let ns = f.ok("notes", json!({"name": "length"}));
    assert_eq!(ns["notes"][0]["at"], m["new"], "{ns}");
    // Untouched: names under `old`/`new`.
    f.ok("define", json!({"source": "(namespace geo)\n(def area 1)"}));
    let r = f.ok("rename_namespace", json!({"old": "geo", "new": "shapes"}));
    assert_eq!(r["moved"][0]["old"], "geo.area", "{r}");
    assert_eq!(r["moved"][0]["new"], "shapes.area", "{r}");
}

/// A member other than its group's first (A1 T9): `index` shows, and its references are
/// `SHORT:N`, which `view` takes back.
#[test]
fn a_recursive_group_member_is_short_with_its_index() {
    let f = fx();
    let r = f.ok(
        "define",
        json!({"source": "(def ev (fn (n) (if (< n 1) true (od (- n 1)))))\n(def od (fn (n) (if (< n 1) false (ev (- n 1)))))"}),
    );
    let items = r["items"].as_array().unwrap();
    let second = items
        .iter()
        .find(|i| i.get("index").is_some())
        .unwrap_or_else(|| panic!("a member with an index: {r}"))
        .clone();
    assert_eq!(second["index"], 1, "{second}");
    assert!(is_short_hex(&second["hash"]), "{second}");
    let name = second["name"].as_str().unwrap().to_string();
    let member = format!("{}:1", second["hash"].as_str().unwrap());
    let v = f.ok("view", json!({"name": member}));
    assert_eq!(v["item"]["name"], json!(name), "{v}");
    assert_eq!(v["item"]["index"], 1, "{v}");
    // history and update's moved show `SHORT:1`.
    let h = f.ok("history", json!({"name": name}));
    assert_eq!(h["entries"][0]["new"], json!(member), "{h}");
    let src = if name == "od" {
        "(def od (fn (n) (if (< n 1) false (ev (- n 1)))))".replace("(< n 1)", "(<= n 0)")
    } else {
        "(def ev (fn (n) (if (< n 1) true (od (- n 1)))))".replace("(< n 1)", "(<= n 0)")
    };
    let u = f.ok("update", json!({"name": name, "source": src}));
    let m = u["moved"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m["name"] == json!(name))
        .unwrap_or_else(|| panic!("{name} moved: {u}"))
        .clone();
    assert_eq!(m["old"], json!(member), "{m}");
    let new = m["new"].as_str().unwrap();
    let (hex, idx) = new.split_once(':').unwrap_or((new, "0"));
    assert!(
        is_short_hex(&json!(hex)) && idx.parse::<u32>().is_ok(),
        "{m}"
    );
    let h = f.ok("history", json!({"name": name}));
    assert_eq!(h["entries"][1]["old"], json!(member), "{h}");
    assert_eq!(h["entries"][1]["new"], m["new"], "{h}");
}

/// DX1 §5: an error line carries each diagnostic as the agent got it; `errors` stays the codes.
#[test]
fn an_error_is_logged_with_its_message_hint_and_fix() {
    let f = fx();
    f.ok("define", json!({"source": "(def frobnicate (fn (x) x))"}));
    let _ = f.call(
        "define",
        json!({"source": "(def g (fn (y) (frobnicat y)))"}),
    );
    let lines = f.log_lines();
    assert!(lines[0].get("diagnostics").is_none(), "{}", lines[0]);
    let l = lines.last().unwrap();
    assert_eq!(l["errors"], json!(["resolve.unknown_var"]), "{l}");
    assert_eq!(l["result"], Value::Null, "{l}");
    let d = &l["diagnostics"][0];
    assert_eq!(d["code"], "resolve.unknown_var", "{l}");
    assert_eq!(d["message"], "unknown variable `frobnicat`", "{l}");
    assert_eq!(d["hint"], "did you mean `frobnicate`?", "{l}");
    assert_eq!(d["fix"]["edit"]["replace_with"], "frobnicate", "{l}");
}
