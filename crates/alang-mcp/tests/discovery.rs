//! DX1: name discovery over the MCP tools (spec docs/superpowers/specs/2026-12-17-alang-dx1-discovery-design.md).

#![allow(clippy::result_large_err)]

use alang_mcp::{Reply, Worker, tools};
use alang_syntax::{Diagnostic, Fix};
use serde_json::{Value, json};

struct Fx {
    w: Worker,
    _dir: tempfile::TempDir,
}

fn fx() -> Fx {
    let dir = tempfile::Builder::new()
        .prefix("alang-mcp-dx1-")
        .tempdir()
        .unwrap();
    let w = Worker::open(dir.path().join("code.db")).unwrap();
    w.call_blocking(|st| {
        st.check_time = Some(std::time::Duration::from_secs(60));
        Ok(Value::Null)
    })
    .unwrap();
    Fx { w, _dir: dir }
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

    /// The first diagnostic of a failed `define` of `src`.
    fn define_err(&self, src: &str) -> Diagnostic {
        self.call("define", json!({ "source": src }))
            .expect_err(src)
            .remove(0)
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

/// `src` with `d`'s edit fix applied.
fn apply(src: &str, d: &Diagnostic) -> String {
    let Some(Fix::Edit(e)) = d.fix.as_deref() else {
        panic!("no edit fix: {d:#?}")
    };
    let mut s = src.to_string();
    s.replace_range(e.offset..e.offset + e.length, &e.replace_with);
    s
}

#[test]
fn aliases_get_a_std_hint_and_a_fix_that_defines() {
    let f = fx();
    for (i, (alias, short)) in [
        ("foldl", "fold"),
        ("fold-left", "fold"),
        ("reduce", "fold"),
        ("foldr", "fold-right"),
        ("list-map", "map"),
        ("mapcar", "map"),
    ]
    .into_iter()
    .enumerate()
    {
        // A name far from the alias: `g-fold-left` would be the checker's (non-std) suggestion.
        let src = format!("(def uses{i} {alias})");
        let d = f.define_err(&src);
        assert_eq!(d.code, "resolve.unknown_var", "{alias}: {d:#?}");
        assert_eq!(
            d.hint.as_deref(),
            Some(
                format!("std has `lib.std.list.{short}`: add `(use std.list)` and write `{short}`")
                    .as_str()
            ),
            "{alias}"
        );
        let fixed = apply(&src, &d);
        f.ok("define", json!({ "source": fixed }));
    }
}

#[test]
fn and_or_list_and_catch_get_hints_without_a_fix() {
    let f = fx();
    for (src, start) in [
        ("(def g (fn (a b) (and a b)))", "alang has no `and`"),
        ("(def g (fn (a b) (or a b)))", "alang has no `or`"),
        ("(def g (list 1 2))", "alang has no `list`"),
        ("(def g (try 1))", "alang has no `try`"),
    ] {
        let d = f.define_err(src);
        assert_eq!(d.code, "resolve.unknown_var", "{src}");
        assert!(
            d.hint.as_deref().is_some_and(|h| h.starts_with(start)),
            "{src}: {d:#?}"
        );
        assert!(d.fix.is_none(), "{src}: {d:#?}");
    }
}

#[test]
fn a_nullary_call_of_a_definition_and_a_misplaced_return_over_mcp() {
    let f = fx();
    f.ok("define", json!({ "source": "(def pi 3)" }));
    let d = f.define_err("(def g (pi))");
    assert_eq!(d.code, "type.not_a_function");
    assert_eq!(
        d.hint.as_deref(),
        Some("`pi` is a value: write `pi`, not `(pi)`")
    );
    f.ok(
        "define",
        json!({ "source": "(effect Ask (ask : (-> Int)))" }),
    );
    let d = f.define_err("(def h (handle (ask) (return (x) x) (ask (k) (k 1))))");
    assert_eq!(d.code, "parse.bad_form");
    assert_eq!(d.message, "`return` must be the last clause of a `handle`");
}

#[test]
fn find_takes_bare_list_and_finds_builtins() {
    let f = fx();
    let r = f.ok(
        "find",
        json!({ "pattern": "(-> (List a) Int)", "include_libs": true }),
    );
    assert!(
        names(&r["items"]).contains(&"lib.std.list.length".to_string()),
        "{r}"
    );
    let r = f.ok("find", json!({ "pattern": "catch" }));
    let b = &r["builtins"][0];
    assert_eq!(b["name"], "catch-fault", "{r}");
    assert_eq!(b["matched"], "name", "{r}");
    assert!(b.get("hash").is_none(), "{r}");
    assert!(b["type"].as_str().unwrap().starts_with("(forall"), "{r}");
    let r = f.ok("find", json!({ "pattern": "(-> String String String)" }));
    let bs = r["builtins"].as_array().unwrap();
    let sa = bs
        .iter()
        .find(|b| b["name"] == "string-append")
        .expect("string-append");
    assert!(sa.get("matched").is_none(), "{r}");
    // Builtins live in no namespace.
    let r = f.ok("find", json!({ "pattern": "catch", "namespace": "geo" }));
    assert!(r.get("builtins").is_none(), "{r}");
    // Nothing matched: no key.
    let r = f.ok("find", json!({ "pattern": "zzzz-nothing" }));
    assert!(r.get("builtins").is_none(), "{r}");
    // A type name that resolves to nothing is still an error.
    assert_eq!(
        f.err("find", json!({ "pattern": "(-> Strng Int)" })),
        "resolve.unknown_type"
    );
}

/// A user's own `foldl` is an ordinary name: the std alias hint never gets in its way.
#[test]
fn a_user_defined_foldl_resolves_normally() {
    let f = fx();
    f.ok(
        "define",
        json!({ "source": "(def foldl (fn (f acc xs) (lib.std.list.fold f acc xs)))" }),
    );
    f.ok(
        "define",
        json!({ "source": "(def total (fn (xs) (foldl (fn (a x) (+ a x)) 0 xs)))" }),
    );
    let r = f.ok("find", json!({ "pattern": "total" }));
    assert_eq!(names(&r["items"]), ["total"], "{r}");
}
