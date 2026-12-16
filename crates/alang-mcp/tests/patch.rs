//! W1b: the `patch` tool (replace the expression at a node path, then `update`), through
//! `tools::dispatch` on the worker as the server calls it.
#![allow(clippy::result_large_err)]

use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::Duration;

use alang_mcp::{Reply, Worker, tools};
use serde_json::{Value, json};

/// The longest any call may take before the test fails instead of hanging.
const WAIT: Duration = Duration::from_secs(120);

/// An image with std, made once for this binary and copied by each fixture (as
/// `workflow.rs`'s `template`).
fn template() -> &'static Path {
    static T: OnceLock<PathBuf> = OnceLock::new();
    T.get_or_init(|| {
        let tmp = Path::new(env!("CARGO_TARGET_TMPDIR"));
        let dir = tempfile::Builder::new()
            .prefix("alang-w1b-tpl-")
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
        let p = tmp.join("alang-w1b-patch-template.db");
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
        .prefix("alang-mcp-w1b-")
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

    /// What a reader of the image sees: names (with hashes and types) and todo.
    fn image(&self) -> Value {
        json!({ "ls": self.ok("ls", json!({})), "todo": self.ok("todo", json!({})) })
    }

    /// Locks `name` as a human would (`alang lock`): no tool does.
    fn lock(&self, name: &str) {
        let name = name.to_string();
        self.w
            .call_blocking(move |st| {
                st.cb.lock(&name).map_err(|d| vec![d])?;
                Ok(Value::Null)
            })
            .unwrap();
    }
}

#[test]
fn patch_replies_as_update_and_breaks_a_dependent_into_todo() {
    let f = fx("(def one 1)\n(def two (+ one 1))");
    let r = f.ok(
        "patch",
        json!({"name": "one", "path": "one/body", "source": "\"s\""}),
    );
    let keys: Vec<_> = r.as_object().unwrap().keys().cloned().collect();
    let u = f.ok("update", json!({"name": "two", "source": "(def two 2)"}));
    let ukeys: Vec<_> = u.as_object().unwrap().keys().cloned().collect();
    assert_eq!(keys, ukeys, "{r}");
    assert_eq!(r["moved"][0]["old_type"], "Int", "{r}");
    assert_eq!(r["moved"][0]["new_type"], "String", "{r}");
    assert_eq!(r["todo"][0]["name"], "two", "{r}");
    assert_eq!(
        f.ok("view", json!({"name": "one"}))["source"],
        "(def one \"s\")"
    );
}

#[test]
fn a_dry_run_patch_keeps_nothing() {
    let f = fx("(def one 1)\n(def two (+ one 1))");
    let (img, generation) = (f.image(), f.generation());
    let r = f.ok(
        "patch",
        json!({"name": "one", "path": "one/body", "source": "\"s\"", "dry_run": true}),
    );
    assert_eq!(r["dry_run"], true, "{r}");
    assert_eq!(r["todo"][0]["name"], "two", "{r}");
    assert_eq!(f.image(), img);
    assert_eq!(f.generation(), generation);
    let real = f.ok(
        "patch",
        json!({"name": "one", "path": "one/body", "source": "\"s\""}),
    );
    assert_eq!(real["todo"], r["todo"]);
    assert!(real.get("dry_run").is_none(), "{real}");
}

#[test]
fn a_locked_law_is_refused_as_update_refuses_it() {
    let f = fx("(def id (fn (x) x))\n(law l (fn (n) (eq (id n) n)))");
    f.lock("l");
    let img = f.image();
    let code = f.err(
        "patch",
        json!({"name": "l", "path": "l/body/fn-body/arg[1]", "source": "(id n)"}),
    );
    let upd = f.err(
        "update",
        json!({"name": "l", "source": "(law l (fn (n) (eq (id n) (id n))))"}),
    );
    assert_eq!(code, upd);
    assert_eq!(code, "spec.locked");
    // A dry run is refused the same way.
    assert_eq!(
        f.err(
            "patch",
            json!({"name": "l", "path": "l/body/fn-body/arg[1]", "source": "(id n)", "dry_run": true}),
        ),
        "spec.locked"
    );
    assert_eq!(f.image(), img);
}

#[test]
fn a_read_only_library_is_refused_as_update_refuses_it() {
    let f = fx("");
    let mut dev = alang_store::Codebase::open_in_memory().unwrap();
    dev.define("(namespace geo)\n(def area (fn (r) (*. r r)))")
        .unwrap();
    let b = dev.pack("geo", None, Some("1")).unwrap();
    alang_mcp::tree::write_bundle(&b, &f.dir.path().join("geo1")).unwrap();
    f.ok("lib_install", json!({"bundle": "geo1"}));
    assert_eq!(
        f.err(
            "patch",
            json!({"name": "lib.geo.area", "path": "area/body/fn-body", "source": "r"}),
        ),
        "lib.read_only"
    );
    assert_eq!(
        f.err(
            "update",
            json!({"name": "lib.geo.area", "source": "(def area (fn (r) r))"}),
        ),
        "lib.read_only"
    );
}

#[test]
fn at_takes_the_short_hash_replies_print() {
    let f = fx("(def f (fn (x) (+ x 1)))");
    let at = f.ok("view", json!({"name": "f"}))["item"]["hash"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(at.len() < 64, "{at}");
    f.ok(
        "patch",
        json!({"name": "f", "path": "f/body/fn-body/arg[1]", "source": "2", "at": at}),
    );
    assert_eq!(
        f.err(
            "patch",
            json!({"name": "f", "path": "f/body/fn-body/arg[1]", "source": "3", "at": at})
        ),
        "patch.stale"
    );
    // Not written as replies print a hash: a usage error, not stale.
    let upper = at.to_ascii_uppercase();
    for bad in [upper.as_str(), &at[..7]] {
        assert_eq!(
            f.err(
                "patch",
                json!({"name": "f", "path": "f/body/fn-body/arg[1]", "source": "3", "at": bad})
            ),
            "patch.bad_at",
            "{bad}"
        );
    }
    assert_eq!(
        f.err(
            "patch",
            json!({"name": "f", "path": "f/body/nope", "source": "3"})
        ),
        "patch.bad_path"
    );
}

/// `tool`'s error diagnostics.
fn errors(f: &Fx, tool: &str, input: Value) -> Vec<alang_syntax::Diagnostic> {
    match f.call(tool, input) {
        Err(ds) => ds,
        Ok(v) => panic!("{tool}: expected an error, got {v}"),
    }
}

#[test]
fn no_fix_when_the_hint_names_several_candidates() {
    // The checker's guess is the user's `string-spli`; the store's std hint adds std's
    // `string.split` after it, so the hint names two candidates.
    let f = fx("(def string-spli (fn (sep s) s))");
    let src = "(def f (fn (s) (string-split \",\" s)))";
    let ds = errors(&f, "define", json!({ "source": src }));
    let hint = ds[0].hint.clone().unwrap_or_default();
    assert!(
        hint.contains("`string-spli`") && hint.contains("std has"),
        "pick another misspelling that triggers the std hint: {hint}"
    );
    assert!(ds[0].fix.is_none(), "{ds:#?}");
}

#[test]
fn a_fix_survives_to_the_mcp_error_json() {
    let f = fx("(def frobnicate (fn (x) x))");
    let src = "(def g (fn (y) (frobnicat y)))";
    let ds = errors(&f, "define", json!({ "source": src }));
    let j = serde_json::to_value(&ds[0]).unwrap();
    assert_eq!(j["fix"]["edit"]["replace_with"], "frobnicate", "{j}");
    assert_eq!(j["fix"]["edit"]["offset"], 16, "{j}");
    // A dry run's error carries the same fix.
    let dry = errors(&f, "define", json!({ "source": src, "dry_run": true }));
    assert_eq!(dry[0].fix, ds[0].fix);
    // So does a patch's, as an edit into the patch's source.
    let pds = errors(
        &f,
        "patch",
        json!({"name": "frobnicate", "path": "frobnicate/body/fn-body", "source": "(frobnicat x)"}),
    );
    let pj = serde_json::to_value(&pds[0]).unwrap();
    assert_eq!(
        pj["fix"],
        json!({"edit": {"offset": 1, "length": 9, "replace_with": "frobnicate"}}),
        "{pj}"
    );
}

#[test]
fn a_name_from_a_failed_define_gets_no_fix() {
    let f = fx("(def foo 1)");
    // `fooo` fails; `g` then names it, and the checker's guess would be `foo`.
    errors(&f, "define", json!({"source": "(def fooo (+ 1 \"s\"))"}));
    let ds = errors(&f, "define", json!({"source": "(def g (fooo 1))"}));
    assert_eq!(ds[0].code, "resolve.unknown_var");
    let hint = ds[0].hint.as_deref().unwrap_or("");
    assert!(hint.contains("failed") && hint.contains("`foo`"), "{ds:#?}");
    assert!(ds[0].fix.is_none(), "{ds:#?}");
}

#[test]
fn a_dry_run_update_or_patch_carries_the_same_fix_json() {
    let f = fx("(def frobnicate (fn (x) x))\n(def g (fn (y) y))");
    let upd = json!({"name": "g", "source": "(def g (fn (y) (frobnicat y)))"});
    let pat = json!({"name": "g", "path": "g/body/fn-body", "source": "(frobnicat y)"});
    for (tool, input, offset) in [("update", upd, 16), ("patch", pat, 1)] {
        let real = errors(&f, tool, input.clone());
        let mut dry_input = input;
        dry_input["dry_run"] = json!(true);
        let dry = errors(&f, tool, dry_input);
        let want = json!({"edit": {"offset": offset, "length": 9, "replace_with": "frobnicate"}});
        for ds in [&real, &dry] {
            let j = serde_json::to_value(&ds[0]).unwrap();
            assert_eq!(j["fix"], want, "{tool}: {j}");
        }
    }
}

#[test]
fn a_todo_fix_is_passable_verbatim_to_patch() {
    let f = fx("(data Shape (Circle Int) (Square Int))\n\
         (def area (fn (s) (match s ((Circle r) r) ((Square w) w))))");
    let u = f.ok(
        "update",
        json!({"name": "Shape", "source": "(data Shape (Circle Int) (Squares Int))"}),
    );
    let in_reply = u["todo"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["name"] == "area")
        .unwrap()
        .clone();
    let todo = f.ok("todo", json!({}));
    let item = todo["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["name"] == "area")
        .unwrap()
        .clone();
    assert_eq!(in_reply["fix"], item["fix"], "{u}");
    let fix = item["fix"]["patch"].clone();
    assert!(fix["at"].as_str().unwrap().len() < 64, "short hash: {fix}");
    f.ok("patch", fix);
    let todo = f.ok("todo", json!({}));
    assert!(
        todo["items"]
            .as_array()
            .unwrap()
            .iter()
            .all(|t| t["name"] != "area"),
        "{todo}"
    );
}

#[test]
fn full_hashes_keeps_a_todo_fix_at_full() {
    let f = fx("(data Shape (Circle Int) (Square Int))\n\
         (def area (fn (s) (match s ((Circle r) r) ((Square w) w))))");
    let u = f.ok(
        "update",
        json!({
            "name": "Shape",
            "source": "(data Shape (Circle Int) (Squares Int))",
            "full_hashes": true,
        }),
    );
    let item = u["todo"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["name"] == "area")
        .unwrap()
        .clone();
    assert_eq!(
        item["fix"]["patch"]["at"].as_str().unwrap().len(),
        64,
        "{item}"
    );
}

#[test]
fn a_todo_entry_whose_hint_the_store_rewrote_to_one_std_name_patches_to_it() {
    // `JNul` is gone; the store's std hint replaces the checker's with std's `JNull` alone,
    // so the fix renames to it.
    let f = fx("(data J (JNul) (JX Int))\n(def nil (JNul))");
    let u = f.ok(
        "update",
        json!({"name": "J", "source": "(data J (Zzzz) (JX Int))"}),
    );
    let item = u["todo"]
        .as_array()
        .unwrap()
        .iter()
        .find(|t| t["name"] == "nil")
        .unwrap_or_else(|| panic!("{u}"))
        .clone();
    assert!(
        item["reason"]
            .as_str()
            .unwrap()
            .starts_with("resolve.unknown_ctor"),
        "{item}"
    );
    // Re-checked as the fix is, the hint is std's, naming only `JNull`.
    let hint =
        f.w.call_blocking(|st| {
            let cx = st.cb.eval_context().map_err(|d| vec![d])?;
            let src = st
                .cb
                .stored_source(alang_store::Kind::Term, "nil")
                .map_err(|d| vec![d])?
                .unwrap();
            let ds = st.cb.debug_redefinition(&cx, "nil", &src).err().unwrap();
            Ok(json!(ds[0].hint))
        })
        .unwrap();
    let hint = hint.as_str().unwrap_or_default();
    assert!(
        hint.starts_with("std has `lib.std.") && hint.matches("`lib.std.").count() == 1,
        "pick another std name: {hint}"
    );
    let fix = item["fix"]["patch"].clone();
    assert_eq!(fix["source"], "(JNull)", "{item}");
    f.ok("patch", fix);
    let todo = f.ok("todo", json!({}));
    assert!(
        todo["items"]
            .as_array()
            .unwrap()
            .iter()
            .all(|t| t["name"] != "nil"),
        "{todo}"
    );
}

#[test]
fn a_define_whose_hint_the_store_rewrote_to_one_std_name_gets_an_edit_to_it() {
    let f = fx("(def unrelated 1)");
    let src = "(def f (fn (s) (string-splt s \",\")))";
    let ds = errors(&f, "define", json!({ "source": src }));
    let hint = ds[0].hint.clone().unwrap_or_default();
    assert!(
        hint.starts_with("std has `lib.std.") && hint.matches("`lib.std.").count() == 1,
        "pick another std misspelling: {hint}"
    );
    let j = serde_json::to_value(&ds[0]).unwrap();
    let e = &j["fix"]["edit"];
    let (off, len) = (
        e["offset"].as_u64().unwrap() as usize,
        e["length"].as_u64().unwrap() as usize,
    );
    assert_eq!(&src[off..off + len], "string-splt", "{j}");
    let to = e["replace_with"].as_str().unwrap();
    assert!(hint.contains(&format!("`{to}`")), "{j}");
    let mut fixed = src.to_string();
    fixed.replace_range(off..off + len, to);
    f.ok("define", json!({ "source": fixed }));
}

#[test]
fn a_missing_arm_fix_from_todo_patches_in_a_hole_that_todo_then_lists() {
    let f = fx("(data Shape (Circle Int) (Square Int))\n\
         (def area (fn (s) (match s ((Circle r) r) ((Square w) w))))");
    f.ok(
        "update",
        json!({"name": "Shape", "source": "(data Shape (Circle Int) (Square Int) (Tri Int))"}),
    );
    let area = |todo: &Value| {
        todo["items"]
            .as_array()
            .unwrap()
            .iter()
            .find(|t| t["name"] == "area")
            .unwrap_or_else(|| panic!("{todo}"))
            .clone()
    };
    let item = area(&f.ok("todo", json!({})));
    assert!(
        item["reason"]
            .as_str()
            .unwrap()
            .starts_with("type.non_exhaustive"),
        "{item}"
    );
    let fix = item["fix"]["patch"].clone();
    assert!(
        fix["source"].as_str().unwrap().ends_with("((Tri _) ?))"),
        "{fix}"
    );
    f.ok("patch", fix);
    let item = area(&f.ok("todo", json!({})));
    assert!(
        item["reason"].as_str().unwrap().starts_with("type.hole"),
        "{item}"
    );
    assert_eq!(item["holes"].as_array().map(Vec::len), Some(1), "{item}");
}
