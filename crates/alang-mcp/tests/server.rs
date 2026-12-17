//! The MCP server in-process, driven by rmcp's own client over an in-memory duplex pipe.

use alang_mcp::server::INSTRUCTIONS;
use alang_mcp::{AlangServer, Worker, tools};
use rmcp::{
    RoleClient, ServiceExt,
    model::{CallToolRequestParams, CallToolResult},
    service::RunningService,
};
use serde_json::{Value, json};

struct Fx {
    client: RunningService<RoleClient, ()>,
    dir: tempfile::TempDir,
}

async fn fx() -> Fx {
    let dir = tempfile::Builder::new()
        .prefix("alang-mcp-server-it-")
        .tempdir()
        .unwrap();
    let worker = Worker::open(dir.path().join("code.db")).unwrap();
    let (server_io, client_io) = tokio::io::duplex(1 << 16);
    tokio::spawn(async move {
        let s = AlangServer::new(worker).serve(server_io).await.unwrap();
        let _ = s.waiting().await;
    });
    let client = ().serve(client_io).await.unwrap();
    Fx { client, dir }
}

impl Fx {
    async fn raw(&self, tool: &str, args: Value) -> CallToolResult {
        let args = args.as_object().unwrap().clone();
        self.client
            .call_tool(CallToolRequestParams::new(tool.to_string()).with_arguments(args))
            .await
            .unwrap_or_else(|e| panic!("{tool}: {e:?}"))
    }

    /// Calls `tool` and returns the parsed `{"ok", "errors"}` body and whether it was an error.
    async fn call(&self, tool: &str, args: Value) -> (Value, bool) {
        let r = self.raw(tool, args).await;
        assert_eq!(r.content.len(), 1);
        let text = &r.content[0].as_text().expect("a text block").text;
        let body: Value = serde_json::from_str(text).unwrap();
        (body, r.is_error == Some(true))
    }

    async fn ok(&self, tool: &str, args: Value) -> Value {
        let (body, is_error) = self.call(tool, args).await;
        assert!(!is_error, "{tool}: {body}");
        assert_eq!(body["errors"], json!([]), "{tool}: {body}");
        body["ok"].clone()
    }

    async fn eval(&self, expr: &str) -> Value {
        self.ok("eval", json!({ "expr": expr })).await
    }
}

/// Asserts that `snippet` appears in the instructions verbatim.
fn shown(snippet: &str) -> &str {
    assert!(
        INSTRUCTIONS.contains(snippet),
        "not in the instructions: {snippet}"
    );
    snippet
}

#[test]
fn the_guide_says_what_args_and_list_are() {
    assert!(INSTRUCTIONS.contains(
        "args : (-> Unit (! [io] (Array String))) (the program's arguments, without its name)"
    ));
    assert!(INSTRUCTIONS.contains("std's is lib.std.list.List"));
}

#[test]
fn the_guide_says_find_matches_names() {
    assert!(INSTRUCTIONS.contains("by type or name"));
}

/// DX1 T4: `find` resolves short type names, so INSTRUCTIONS no longer says it needs full ones.
#[test]
fn the_instructions_no_longer_say_find_needs_full_names() {
    assert!(!INSTRUCTIONS.contains("`find` patterns need full names"));
    shown("`find` (by type or name, builtins included, or note text with docs: true)");
    assert_eq!(INSTRUCTIONS.lines().count(), 65);
}

#[tokio::test(flavor = "multi_thread")]
async fn lists_tools_and_advertises_them() {
    let f = fx().await;
    let info = f.client.peer_info().expect("server info");
    assert!(info.capabilities.tools.is_some());
    let server = info.server_info.as_ref().unwrap();
    assert_eq!(server.name, "alang");
    assert_eq!(server.version, env!("CARGO_PKG_VERSION"));
    assert_eq!(info.instructions.as_deref(), Some(INSTRUCTIONS));

    let listed = f.client.list_all_tools().await.unwrap();
    let mut names: Vec<String> = listed.iter().map(|t| t.name.to_string()).collect();
    names.sort();
    let mut want: Vec<String> = tools::TOOLS.iter().map(|s| s.to_string()).collect();
    want.sort();
    assert_eq!(names, want);
    for t in &listed {
        assert!(
            t.description
                .as_deref()
                .is_some_and(|d| d.contains("Result")),
            "{}",
            t.name
        );
    }
    let define = listed.iter().find(|t| t.name == "define").unwrap();
    assert!(
        define
            .input_schema
            .get("properties")
            .unwrap()
            .get("source")
            .is_some()
    );
}

#[tokio::test(flavor = "multi_thread")]
async fn define_and_eval_over_mcp() {
    let f = fx().await;
    let items = f
        .ok("define", json!({"source": "(def inc (fn (x) (+ x 1)))"}))
        .await;
    assert_eq!(items["items"][0]["name"], "inc");
    assert_eq!(items["items"][0]["type"], "(-> Int Int)");
    assert_eq!(
        f.eval("(inc 41)").await,
        json!({"value": "42", "type": "Int", "stdout": ""})
    );

    // Errors come back as `isError` with structured diagnostics and a null result.
    let (body, is_error) = f.call("define", json!({"source": "(def inc 1)"})).await;
    assert!(is_error, "{body}");
    assert_eq!(body["ok"], Value::Null);
    assert_eq!(body["errors"][0]["code"], "store.name_exists");

    // `typeof` is exposed under its own name, and `todo` takes no arguments.
    assert_eq!(
        f.ok("typeof", json!({"expr": "(fn (x) x)"})).await,
        json!({"type": "(forall (a) (-> a a))"})
    );
    assert_eq!(f.ok("todo", json!({})).await, json!({"items": []}));
}

/// Every example in the instructions, defined or evaluated through the server.
#[tokio::test(flavor = "multi_thread")]
async fn the_instructions_examples_work() {
    let f = fx().await;
    for src in [
        "(data (List a) (Nil) (Cons a (List a)))",
        "(data (Expr t) (Lit : (-> Int (Expr Int))) (IsZero : (-> (Expr Int) (Expr Bool))))",
        "(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))",
        "(def inc : (-> Int Int) (fn (x) (+ x 1)))",
        "(def ev : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((IsZero x) (eq (ev x) 0)))))",
        "(def two (quote 2))",
        "(def four (splice (quote (+ (splice two) (splice two)))))",
        "(def main (fn () (println \"hello\")))",
    ] {
        f.ok("define", json!({ "source": shown(src) })).await;
    }

    let cases: &[(&str, &str, &str)] = &[
        ("42", "42", "Int"),
        ("-7", "-7", "Int"),
        ("1.5", "1.5", "Float"),
        ("\"text\"", "\"text\"", "String"),
        ("#\\a", "#\\a", "Char"),
        ("true", "true", "Bool"),
        ("false", "false", "Bool"),
        ("unit", "unit", "Unit"),
        ("(let ((x 1) (y x)) y)", "1", "Int"),
        ("(if (< 1 2) 1 0)", "1", "Int"),
        ("(the Int 5)", "5", "Int"),
        ("(do (println \"a\") 1)", "1", "Int"),
        (
            "(letrec ((f (fn (n) (if (< n 1) 0 (f (- n 1)))))) (f 3))",
            "0",
            "Int",
        ),
        (
            "(match (Cons 1 (Nil)) ((Cons h _) h) ((Nil) 0))",
            "1",
            "Int",
        ),
        ("(length (Cons 1 (Nil)))", "1", "Int"),
        ("(ev (IsZero (Lit 0)))", "true", "Bool"),
        ("four", "4", "Int"),
    ];
    for (expr, value, ty) in cases {
        let r = f.eval(shown(expr)).await;
        assert_eq!(r["value"], *value, "{expr}: {r}");
        assert_eq!(r["type"], *ty, "{expr}: {r}");
    }
    for (expr, ty) in [
        ("(fn (x y) (+ x y))", "(-> Int Int Int)"),
        ("((fn (x y) (+ x y)) 1)", "(-> Int Int)"),
        ("(Nil)", "(forall (a) (List a))"),
        ("(Cons 1 (Nil))", "(List Int)"),
        ("(quote 2)", "(Code Int)"),
        (
            "(fn (f x) (f x))",
            "(forall (a b e) (-> (-> a (! e b)) a (! e b)))",
        ),
    ] {
        let r = f.ok("typeof", json!({ "expr": shown(expr) })).await;
        assert_eq!(r["type"], ty, "{expr}");
    }
    for (expr, ty) in [
        ("inc", "(-> Int Int)"),
        ("length", "(forall (a) (-> (List a) Int))"),
    ] {
        let r = f.ok("typeof", json!({ "expr": expr })).await;
        assert_eq!(r["type"], ty, "{expr}");
    }
    shown("inc above is (-> Int Int)");
    shown("as in length");
    // The effects example: div, then the claim that removes it.
    let down = "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))";
    f.ok("define", json!({ "source": shown(down) })).await;
    let ty = f.ok("typeof", json!({ "expr": "down" })).await;
    assert_eq!(ty["type"], *shown("(-> Int (! [div] Int))"));
    f.ok("define", json!({ "source": shown("(assume-total down)") }))
        .await;
    let ty = f.ok("typeof", json!({ "expr": "down" })).await;
    assert_eq!(ty["type"], "(-> Int Int)");
    let a = f.ok("assumptions", json!({})).await;
    assert_eq!(a["assumptions"][0]["name"], "down", "{a}");
    f.ok("unassume", json!({ "name": "down" })).await;
    // Matching a type that takes itself as a function argument adds div.
    f.ok(
        "define",
        json!({ "source": shown("(data Bad (Bad (-> Bad Int)))") }),
    )
    .await;
    let ty = f
        .ok(
            "typeof",
            json!({ "expr": "(fn (b) (match b ((Bad g) 0)))" }),
        )
        .await;
    assert_eq!(ty["type"], "(-> Bad (! [div] Int))", "{ty}");
    let r = f.eval("(main)").await;
    assert_eq!(r["stdout"], "hello\n");
    assert_eq!(r["type"], "Unit");

    // A bare constructor is an error, as the instructions say.
    let (body, is_error) = f.call("eval", json!({"expr": "Nil"})).await;
    assert!(is_error);
    assert_eq!(body["errors"][0]["code"], "parse.bare_constructor");

    // The diagnostic shape shown: a type error inside `length`'s second arm.
    let (body, is_error) = f
        .call(
            "update",
            json!({
                "name": "length",
                "source": "(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) \"x\"))))",
            }),
        )
        .await;
    assert!(is_error, "{body}");
    let d = &body["errors"][0];
    assert_eq!(d["code"], *shown("type.mismatch"));
    assert_eq!(d["path"], *shown("length/body/fn-body/arm[1]/rhs"));
}

fn log_lines(dir: &std::path::Path) -> Vec<Value> {
    std::fs::read_to_string(alang_mcp::log::path(&dir.join("code.db")))
        .unwrap_or_default()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect()
}

/// Bad parameters come back in the usual body, not as a JSON-RPC error, and are logged.
#[tokio::test(flavor = "multi_thread")]
async fn bad_parameters_are_a_normal_error_and_logged() {
    let f = fx().await;
    let (body, is_error) = f.call("eval", json!({"exprx": "1"})).await;
    assert!(is_error, "{body}");
    assert_eq!(body["ok"], Value::Null);
    assert_eq!(body["errors"][0]["code"], "mcp.bad_params", "{body}");
    let (body, is_error) = f.call("define", json!({"source": 7})).await;
    assert!(is_error);
    assert_eq!(body["errors"][0]["code"], "mcp.bad_params", "{body}");
    let lines = log_lines(f.dir.path());
    assert_eq!(lines.len(), 2, "{lines:?}");
    assert_eq!(lines[0]["tool"], "eval");
    assert_eq!(lines[0]["input"], json!({"exprx": "1"}));
    assert_eq!(lines[0]["errors"], json!(["mcp.bad_params"]));
    assert_eq!(lines[1]["tool"], "define");
}

/// An unknown tool is answered and logged like any other call.
#[tokio::test(flavor = "multi_thread")]
async fn unknown_tools_are_a_normal_error_and_logged() {
    let f = fx().await;
    let (body, is_error) = f.call("frobnicate", json!({})).await;
    assert!(is_error);
    assert_eq!(body["errors"][0]["code"], "mcp.unknown_tool", "{body}");
    let lines = log_lines(f.dir.path());
    assert_eq!(lines.len(), 1);
    assert_eq!(lines[0]["tool"], "frobnicate");
}

#[tokio::test(flavor = "multi_thread")]
async fn schemas_still_come_from_the_parameter_types() {
    let f = fx().await;
    let listed = f.client.list_all_tools().await.unwrap();
    let eval = listed.iter().find(|t| t.name == "eval").unwrap();
    let props = eval.input_schema.get("properties").unwrap();
    for field in ["expr", "max_steps", "timeout_ms"] {
        assert!(props.get(field).is_some(), "{field}");
    }
    assert_eq!(eval.input_schema.get("required"), Some(&json!(["expr"])));
    let build = listed.iter().find(|t| t.name == "build").unwrap();
    assert!(build.input_schema["properties"].get("output").is_some());
    let todo = listed.iter().find(|t| t.name == "todo").unwrap();
    assert_eq!(todo.input_schema["type"], "object");
}

#[tokio::test(flavor = "multi_thread")]
async fn the_limits_and_the_call_order_are_stated() {
    for s in [
        "`timeout_ms` raises eval's time budget",
        "1 MiB",
        "`mcp.too_large`",
        "at eval time and at build time",
        "`seed` (an integer)",
        "clock: \"real\"",
        "`splice.io`",
        "`expanded`",
    ] {
        assert!(INSTRUCTIONS.contains(s), "{s}");
    }
    // A1 Task 0: eval's limits and the call order live in the tool descriptions.
    let f = fx().await;
    let tools = f.client.list_all_tools().await.unwrap();
    let d = |name: &str| {
        tools
            .iter()
            .find(|t| t.name == name)
            .and_then(|t| t.description.as_deref())
            .expect("a tool with a description")
    };
    let eval = d("eval");
    for s in [
        "default 5000",
        "default and maximum 1000000000",
        "at most 60000",
        "heap",
        "1 MiB of captured output",
        "off the queue",
        "as of its arrival",
    ] {
        assert!(eval.contains(s), "eval: {s}");
    }
    // The call order of a tool answered on the worker (`one_at_a_time!`).
    assert!(
        d("debug_start").contains("default and maximum 1000000000"),
        "debug_start"
    );
    assert!(d("define").contains("wait for each reply"), "define");
}

#[tokio::test(flavor = "multi_thread")]
async fn the_file_sandbox_is_described() {
    for s in [
        "fs.not_allowed",
        "--allow-fs",
        "(Err (Other \"not allowed\"))",
    ] {
        assert!(INSTRUCTIONS.contains(s), "{s}");
    }
    let f = fx().await;
    let tools = f.client.list_all_tools().await.unwrap();
    let d = |name: &str| {
        tools
            .iter()
            .find(|t| t.name == name)
            .and_then(|t| t.description.as_deref())
            .unwrap_or("")
            .to_string()
    };
    for s in ["fs.not_allowed", "--allow-fs", "redacted"] {
        assert!(d("eval").contains(s), "eval: {s}");
    }
    assert!(d("debug_start").contains("File access and the network follow eval's rules"));
}

#[tokio::test(flavor = "multi_thread")]
async fn every_tool_description_states_the_call_order() {
    let f = fx().await;
    let tools = f.client.list_all_tools().await.unwrap();
    let pooled = [
        "eval",
        "check",
        "debug_start",
        "debug_step",
        "debug_eval",
        "debug_watch",
        "debug_snapshot",
        "debug_rewind",
        "debug_fork",
        "debug_redefine",
    ];
    // Pooled, and a cancellation halts it (`run_cancellable`): `debug_rewind` and
    // `debug_redefine` are pooled but run to their end.
    let cancellable = pooled
        .iter()
        .filter(|&&t| t != "debug_rewind" && t != "debug_redefine");
    for t in &tools {
        let d = t.description.as_deref().unwrap_or("");
        if pooled.contains(&t.name.as_ref()) {
            assert!(d.contains("runs off the queue"), "{}: {d}", t.name);
            let halts = d.contains("Cancelling the request stops its run");
            let listed = cancellable.clone().any(|&c| c == t.name);
            assert_eq!(halts, listed, "{}: {d}", t.name);
        } else {
            assert!(d.contains("one at a time"), "{}: {d}", t.name);
        }
        if t.name == "debug_snapshot" {
            assert!(
                d.contains("A cancelled `debug_snapshot` keeps nothing"),
                "{d}"
            );
        }
        if t.name == "debug_rewind" {
            assert!(
                d.contains("A cancelled `debug_rewind` still rewinds"),
                "{d}"
            );
        }
        if t.name == "debug_redefine" {
            assert!(
                d.contains("a cancelled `debug_redefine` still applies"),
                "{d}"
            );
            // The commit rule (A19): this session is kept, others go stale; a refusal keeps
            // the redefinition session-only.
            assert!(
                d.contains("this session stays usable")
                    && d.contains("every other session goes stale")
                    && d.contains("\"commit_refused\"")
                    && d.contains("even if the session was ended meanwhile")
                    && d.contains("back to the code the session started with removes"),
                "{d}"
            );
        }
        if t.name == "debug_start" {
            assert!(d.contains("`debug_redefine`"), "{d}");
        }
    }
}

#[test]
fn instructions_name_every_builtin_and_prelude_type() {
    for (name, _) in alang_types::BUILTINS {
        assert!(
            alang_mcp::INSTRUCTIONS.contains(name),
            "INSTRUCTIONS omit `{name}`"
        );
    }
    for (name, _) in alang_types::PRELUDE
        .iter()
        .chain(alang_types::PRELUDE_NET)
        .chain(alang_types::PRELUDE_TLS)
    {
        assert!(
            alang_mcp::INSTRUCTIONS.contains(name),
            "INSTRUCTIONS omit `{name}`"
        );
    }
}

#[test]
fn the_instructions_explain_catch_fault_and_within() {
    // N7a: within ms f with ms <= 0 has already expired, which timeout 0 has not (orchestrator,
    // 2026-11-30: the contrast must be stated).
    for s in [
        "catch-fault",
        "within ms f",
        "unlike timeout 0",
        "stack overflow",
        "deadlock",
        "eval.panic",
        "within and catch-fault callbacks may",
    ] {
        assert!(INSTRUCTIONS.contains(s), "{s}");
    }
}

#[test]
fn the_instructions_mention_the_http_server() {
    // N7a: std.http's server side, on the Net line (no new line).
    for s in [
        "http-serve",
        "server-run",
        "server-stop",
        "http-test",
        "srv = (http-serve server-defaults app l)",
        "(server-stop grace srv)",
        "(http-test req app)",
        "(router-handler (routes",
        "(json-body req)",
        "lib.std.http.http-serve",
        // N7b: effect-style handlers, on the same line.
        "http-handler",
        "set-status",
        "(http-handler (fn (req) …)) handles Respond",
        "the first write sends the head, then each write streams",
        "lib.std.http.http-handler",
    ] {
        assert!(INSTRUCTIONS.contains(s), "{s}");
    }
    assert!(INSTRUCTIONS.lines().count() <= 65);
}

#[test]
fn the_instructions_say_real_path_obeys_the_file_sandbox() {
    // N7a: real-path is policed on its input and its result, like the other file builtins.
    for s in [
        "real-path : (-> String (! [io exn] (Result String IoError)))",
        "real-path too, on its input and its result",
    ] {
        assert!(INSTRUCTIONS.contains(s), "{s}");
    }
}

#[test]
fn the_instructions_explain_the_evidence_levels() {
    for s in [
        "example",
        "sampled",
        "exhaustive",
        "`exhaustive: true`",
        "`bound`",
        "`complete`",
        "proved",
        "`prove:true`",
        "assume-total",
    ] {
        assert!(INSTRUCTIONS.contains(s), "{s}");
    }
}

/// The type after its prenex `forall`, as the instructions show builtin types.
fn without_forall(ty: &str) -> &str {
    let Some(rest) = ty.strip_prefix("(forall (") else {
        return ty;
    };
    let close = rest.find(')').unwrap();
    rest[close + 1..].trim_start().strip_suffix(')').unwrap()
}

/// The balanced S-expression at the start of `s`.
fn balanced(s: &str) -> &str {
    let mut depth = 0;
    for (i, c) in s.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return &s[..=i];
                }
            }
            _ => {}
        }
    }
    panic!("unbalanced: {s}")
}

/// Every `NAME ... : TYPE` the instructions show for a builtin is its real type, rows included.
#[test]
fn builtin_types_shown_are_their_real_types() {
    let builtin = |t: &str| alang_types::BUILTINS.iter().any(|(n, _)| *n == t);
    // What precedes ` : (` when it is not a builtin: constructor signatures, annotations, and
    // the ends of the examples whose types are shown. Anything else is a typo.
    let not_builtin = [
        "(Lit", "(IsZero", "inc", "ev", "sort", "x))", "1)))))", "(get", "(put",
    ];
    let mut shown_types = Vec::new();
    for (at, _) in INSTRUCTIONS.match_indices(" : (") {
        let ty = balanced(&INSTRUCTIONS[at + 3..]);
        let before: Vec<&str> = INSTRUCTIONS[..at].split_whitespace().rev().collect();
        if !builtin(before[0]) {
            assert!(
                not_builtin.contains(&before[0]),
                "`{} : {ty}` names no builtin",
                before[0]
            );
            continue;
        }
        for name in before.into_iter().take_while(|t| builtin(t)) {
            shown_types.push((name, ty));
        }
    }
    let mut names: Vec<&str> = shown_types.iter().map(|(n, _)| *n).collect();
    names.sort_unstable();
    assert_eq!(
        names,
        [
            "append-file",
            "args",
            "bytes->string",
            "bytes-from-array",
            "catch-fault",
            "cwd",
            "env-var",
            "file-info",
            "list-dir",
            "now-ms",
            "println",
            "random-seed",
            "read-file",
            "read-file-bytes",
            "read-line",
            "real-path",
            "sleep",
            "spawn",
            "string->float",
            "timeout",
            "wall-ms",
            "write-file",
            "write-file-bytes",
        ]
    );
    let dir = tempfile::Builder::new()
        .prefix("alang-mcp-builtin-types-")
        .tempdir()
        .unwrap();
    let w = Worker::open(dir.path().join("code.db")).unwrap();
    for (name, ty) in shown_types {
        let name_s = name.to_string();
        let r = w
            .call_blocking(move |st| tools::dispatch(st, "typeof", json!({ "expr": name_s })))
            .unwrap();
        let real = r["type"].as_str().unwrap();
        assert_eq!(
            without_forall(real),
            ty,
            "{name}: the instructions show {ty}, but it is {real}"
        );
    }
}

#[test]
fn the_instructions_explain_effects() {
    for s in [
        "(! [io exn]",
        "[] means pure",
        "occurs once",
        "(! [] B)",
        "(! [io | e] B)",
        "div",
        "assume-total",
        "`assumptions`",
        "`unassume`",
        "lockable",
        "spec.effectful_property",
        "effect.*",
        "effect.assumption_stale",
    ] {
        assert!(INSTRUCTIONS.contains(s), "{s}");
    }
}

#[test]
fn the_instructions_explain_handlers() {
    for s in [
        "(effect (State s)",
        "(handle ",
        "(return (x)",
        "deep",
        "type.unhandled_effect",
        "type.handler_ops",
        "eval.resumed_twice",
        "(law put-get",
        "effect.law_effects",
        "(conforms with-memory-store Store)",
        "with-memory-store/put-get",
        "model handler",
        "with-real-fs",
        "with-memory-fs",
        "debug expressions",
    ] {
        assert!(INSTRUCTIONS.contains(s), "{s}");
    }
    assert!(!INSTRUCTIONS.contains("main, evaluated expressions"));
    assert!(INSTRUCTIONS.lines().count() <= 65);
}

/// The Handlers line's law and conformance examples define and check as shown (V8).
#[tokio::test(flavor = "multi_thread")]
async fn the_instructions_law_and_conformance_examples_work() {
    let f = fx().await;
    let law = shown("(law put-get (fn (k v) (do (put k v) (eq (get k) (Some v)))))");
    let src = format!(
        "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int))) {law})\n\
         (def lookup (fn (k xs) (match xs ((Nil) (None)) ((Cons (Pair j v) r) (if (eq j k) (Some v) (lookup k r))))))\n\
         (def with-memory-store (fn (th) ((handle (th unit)\n\
           (put (k v resume) (fn (s) ((resume unit) (Cons (Pair k v) s))))\n\
           (get (k resume) (fn (s) ((resume (lookup k s)) s)))\n\
           (return (x) (fn (s) x))) (Nil))))\n\
         {}",
        shown("(conforms with-memory-store Store)")
    );
    f.ok(
        "define",
        json!({ "source": format!("(use std.list)\n{src}") }),
    )
    .await;
    let ty = f.ok("typeof", json!({ "expr": "with-memory-store" })).await;
    assert_eq!(
        without_forall(ty["type"].as_str().unwrap()),
        "(-> (-> Unit (! [Store | e] a)) (! e a))"
    );
    let r = f
        .ok(
            "check",
            json!({ "name": shown("with-memory-store/put-get") }),
        )
        .await;
    assert_eq!(r["checks"][0]["status"], "passed", "{r}");
}

/// Dropping `call_tool`'s future sends `notifications/cancelled` (rmcp's client), which halts
/// the eval's run (C5 plan, A4). rmcp sends no reply; the log still records the run.
#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn a_cancelled_eval_stops_and_the_session_carries_on() {
    let f = fx().await;
    let call = f.raw(
        "eval",
        json!({"expr": "(let ((u (println \"partial\"))) (sleep 60000))",
               "clock": "real", "timeout_ms": 60000}),
    );
    assert!(
        tokio::time::timeout(std::time::Duration::from_millis(300), call)
            .await
            .is_err()
    );
    // The run stops: its log line appears long before the 60 s sleep would end.
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(20);
    loop {
        let lines = log_lines(f.dir.path());
        if let Some(l) = lines.iter().find(|l| l["tool"] == "eval") {
            assert_eq!(l["errors"], json!(["eval.cancelled"]), "{l}");
            break;
        }
        assert!(
            std::time::Instant::now() < deadline,
            "no eval log line within 20 s (the eval kept running, or was never sent)"
        );
        tokio::time::sleep(std::time::Duration::from_millis(50)).await;
    }
    assert_eq!(f.eval("(+ 1 1)").await["value"], "2");
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn concurrent_evals_over_mcp_each_get_their_own_reply() {
    let f = fx().await;
    f.ok("define", json!({"source": "(def sq (fn (x) (* x x)))"}))
        .await;
    let e = |i: u32| f.ok("eval", json!({"expr": format!("(sq {i})")}));
    let (a, b, c, d) = tokio::join!(e(1), e(2), e(3), e(4));
    for (i, r) in [a, b, c, d].iter().enumerate() {
        let n = (i + 1) * (i + 1);
        assert_eq!(r["value"], json!(n.to_string()));
    }
}

#[tokio::test(flavor = "multi_thread")]
async fn the_tool_descriptions_explain_data_options() {
    let f = fx().await;
    let tools = f.client.list_all_tools().await.unwrap();
    let desc = |name: &str| {
        tools
            .iter()
            .find(|t| t.name == name)
            .and_then(|t| t.description.as_deref())
            .unwrap_or_default()
            .to_string()
    };
    let check = desc("check");
    for want in [
        "check.ungeneratable",
        "T/round-trip",
        "`check T`",
        "opaque",
        "canonical-via",
    ] {
        assert!(check.contains(want), "check: {want} missing");
    }
    for tool in ["ls", "view"] {
        let d = desc(tool);
        for want in ["(opaque)", "(generate-via", "(canonical-via"] {
            assert!(d.contains(want), "{tool}: {want} missing");
        }
    }
}

#[test]
fn the_instructions_mention_dry_run() {
    assert!(INSTRUCTIONS.contains(
        "`dry_run: true` (define/update/fill/patch) replies the same and changes nothing"
    ));
    assert_eq!(INSTRUCTIONS.lines().count(), 65);
}

/// Agents learn `patch` and that a `fix` applies as is (W1b T8).
#[test]
fn the_instructions_mention_patch_and_fix() {
    shown(
        "`patch {name, path, source, at?}` replaces the expression at an error's path, then is an `update`",
    );
    shown(
        "may carry \"fix\": {\"edit\": {offset, length, replace_with}} (byte offsets; splice into the source you sent) or {\"patch\": {...}} (pass to `patch` as is)",
    );
    assert_eq!(INSTRUCTIONS.lines().count(), 65);
    assert!(INSTRUCTIONS.chars().count() <= 21_000);
}

#[test]
fn the_instructions_mention_context() {
    for s in [
        "`context` (a name's type, dependencies, dependents with todo reasons, check and lock state; no source)",
        "view, context, dependents, dependencies, history take a hash prefix",
    ] {
        assert!(INSTRUCTIONS.contains(s), "{s}");
    }
    assert_eq!(INSTRUCTIONS.lines().count(), 65);
}

/// DX1 T5 (OPEN-15): the one clause on lean library listings.
#[test]
fn the_instructions_mention_lean_listings() {
    shown(
        "In libraries, `ls`/`find` skip specs, laws and internal names and say how many; `kinds` lists them.",
    );
    assert_eq!(INSTRUCTIONS.lines().count(), 65);
    assert!(INSTRUCTIONS.chars().count() <= 21_000);
}

/// DX1b: a spec restates its target's type (`spec NAME : TYPE`); agents dropped the `: TYPE`.
#[test]
fn the_instructions_say_a_spec_restates_its_type() {
    shown(
        "Specs first, always with the type (`spec NAME : TYPE`): (spec sort : (-> (List Int) (List Int))",
    );
    assert_eq!(INSTRUCTIONS.lines().count(), 65);
    assert!(INSTRUCTIONS.chars().count() <= 21_000);
}
