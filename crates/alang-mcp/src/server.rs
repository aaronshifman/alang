//! The MCP server: one rmcp tool per entry in [`tools::TOOLS`], each forwarding to the worker
//! through [`tools::dispatch`]. Every tool replies with one text block holding
//! `{"ok": RESULT-or-null, "errors": [DIAGNOSTIC ...]}`; a reply with errors is marked `isError`.

use std::path::PathBuf;

use rmcp::{
    ErrorData as McpError, ServerHandler, ServiceExt,
    handler::server::{router::tool::ToolRouter, wrapper::Parameters},
    model::{CallToolResult, ContentBlock, Implementation, ServerCapabilities, ServerConfig},
    tool, tool_handler, tool_router,
};
use serde_json::{Value, json};

use crate::tools;
use crate::worker::{Reply, Worker};

/// The server's introduction to alang, sent to the agent at initialisation. Every example in it
/// is defined or evaluated by `tests/server.rs`.
pub const INSTRUCTIONS: &str = r#"alang: a small, strictly typed functional language. Its code lives in a codebase (an image of hashed definitions), not in files; you read and change it only through these tools.

Syntax: canonical S-expressions, one way to write each construct, no precedence. `;` starts a comment (comments are not stored).
Top-level forms (for `define` and `update`):
  (data (List a) (Nil) (Cons a (List a)))                       ; a data type: (data Name CTOR ...) or (data (Name a ...) CTOR ...)
  (data (Expr t) (Lit : (-> Int (Expr Int))) (IsZero : (-> (Expr Int) (Expr Bool))))   ; GADT: constructors with full signatures
  (def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))   ; type inferred
  (def inc : (-> Int Int) (fn (x) (+ x 1)))                        ; with a type annotation
  (def ev : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((IsZero x) (eq (ev x) 0)))))   ; a GADT match needs an annotation
Expressions:
  literals: 42  -7  1.5  "text"  #\a  true  false  unit
  (fn (x y) (+ x y))   (let ((x 1) (y 2)) (* x y))   (if (< 1 2) "yes" "no")   (the Int 5)
  (match (Cons 1 (Nil)) ((Cons h _) h) ((Nil) 0))   ; patterns: _, a variable, a literal, (Ctor PAT ...)
  Constructors are always applied in parentheses: (Nil), (Cons 1 (Nil)). A bare Nil is an error.
  Functions are curried: (-> A B C) is (-> A (-> B C)), so ((fn (x y) (+ x y)) 1) is a function.
  Zero-argument forms mean a Unit argument: (fn () e) takes unit, (f) is (f unit), (-> R) is (-> Unit R).
Types: Int (63-bit) Float Bool Char String Unit (Array a) (Ref a) (Code a), your data types like (List a),
  functions (-> A B R), and prenex (forall (a b) T). There are no type classes.
Staging: (quote e) has type (Code T) when e : T. (splice c) inserts the code c inside a quote; a def whose
  whole body is (splice e) is expanded at build time:
  (def two (quote 2))
  (def four (splice (quote (+ (splice two) (splice two)))))      ; four evaluates to 4
Builtins: + - * / % < <= > >= (Int); +. -. *. /. <. <=. >. >=. (Float); int->float float->int not;
  eq compare hash show (any type without functions in it); string-append string-length string-char-at
  substring char->int int->char char->string; array-new array-length array-get array-set! array-push!;
  ref ref-get ref-set!; print println (adds a newline) read-file args exit panic.
A program's entry point has type (-> Unit Unit):
  (def main (fn () (println "hello")))

Workflow:
  1. `define` new data types and definitions (one or more forms; they may refer to each other).
  2. `eval` expressions against them, e.g. (length (Cons 1 (Nil))) or (ev (IsZero (Lit 0))); `typeof` checks without running.
  3. `update` a name with a new form. Dependents are re-checked; the ones that break go to `todo`.
  4. `build` a definition of type (-> Unit Unit) into a native executable.
  Explore with `ls`, `view`, `find` (by type), `dependents`, `dependencies`, `history`; `rename` renames.
Every tool returns one JSON text: {"ok": RESULT or null, "errors": [...]}. Each error is structured:
  {"code": "type.mismatch", "message": ..., "path": "length/body/fn-body/arm[1]/rhs", "expected": ..., "actual": ..., "hint": ...}
  Codes are stable and namespaced by phase (parse.*, resolve.*, type.*, store.*, eval.*, build.*, mcp.*, internal).
  Paths locate the error in the definition's syntax tree. A failed call changes nothing."#;

#[derive(Clone)]
pub struct AlangServer {
    worker: Worker,
    tool_router: ToolRouter<Self>,
}

/// Wraps a tool's reply as `{"ok", "errors"}` text, marked as an error when there are errors.
fn reply(r: Reply) -> CallToolResult {
    let (ok, errors) = match r {
        Ok(v) => (v, Vec::new()),
        Err(ds) => (Value::Null, ds),
    };
    let failed = !errors.is_empty();
    let body = json!({ "ok": ok, "errors": errors });
    let text = vec![ContentBlock::text(body.to_string())];
    if failed {
        CallToolResult::error(text)
    } else {
        CallToolResult::success(text)
    }
}

fn input<T: serde::Serialize>(p: Parameters<T>) -> Value {
    serde_json::to_value(p.0).unwrap_or(Value::Null)
}

#[tool_router(router = tool_router)]
impl AlangServer {
    pub fn new(worker: Worker) -> Self {
        AlangServer {
            worker,
            tool_router: Self::tool_router(),
        }
    }

    async fn run(&self, tool: &'static str, input: Value) -> Result<CallToolResult, McpError> {
        Ok(reply(
            self.worker
                .call(move |st| tools::dispatch(st, tool, input))
                .await,
        ))
    }

    #[tool(
        description = "Add new data types and definitions: one or more top-level forms, `(data …)` or `(def …)`, all with new names. They may refer to each other and to existing definitions. Either every form is added or, if any is invalid or a name exists, nothing is. Result: {\"items\": [{\"kind\": \"data\"|\"term\", \"name\", \"hash\", \"index\", \"type\"}]}."
    )]
    async fn define(&self, p: Parameters<tools::DefineParams>) -> Result<CallToolResult, McpError> {
        self.run("define", input(p)).await
    }

    #[tool(
        description = "Replace an existing data type or definition by name with one new form. Dependents are re-checked against it and moved to the new version; those that no longer type-check, or whose type changes, go on the todo list. Result: {\"moved\": [{\"kind\", \"name\", \"old\", \"new\"}], \"todo\": [{\"kind\", \"name\", \"reason\"}]}."
    )]
    async fn update(&self, p: Parameters<tools::UpdateParams>) -> Result<CallToolResult, McpError> {
        self.run("update", input(p)).await
    }

    #[tool(
        description = "Type-check and run an expression against the current definitions, in the interpreter, with step and time budgets. Result: {\"value\": printed value, \"type\", \"stdout\"}, or {\"exit_code\", \"type\", \"stdout\"} if it called `exit`. A runtime fault is an `eval.*` error."
    )]
    async fn eval(&self, p: Parameters<tools::EvalParams>) -> Result<CallToolResult, McpError> {
        self.run("eval", input(p)).await
    }

    #[tool(
        name = "typeof",
        description = "Type-check an expression against the current definitions without running it. Result: {\"type\"}, e.g. {\"type\": \"(forall (a) (-> a a))\"}."
    )]
    async fn type_of(
        &self,
        p: Parameters<tools::TypeofParams>,
    ) -> Result<CallToolResult, McpError> {
        self.run("typeof", input(p)).await
    }

    #[tool(
        description = "Show a data type or definition: its canonical source and its item. Result: {\"item\": {\"kind\", \"name\", \"hash\", \"index\", \"type\"}, \"source\"}."
    )]
    async fn view(&self, p: Parameters<tools::NameParams>) -> Result<CallToolResult, McpError> {
        self.run("view", input(p)).await
    }

    #[tool(
        description = "List the current data types and definitions that refer directly to the given one. Result: {\"items\": [{\"kind\", \"name\", \"hash\", \"index\", \"type\"}]}."
    )]
    async fn dependents(
        &self,
        p: Parameters<tools::NameParams>,
    ) -> Result<CallToolResult, McpError> {
        self.run("dependents", input(p)).await
    }

    #[tool(
        description = "List the data types and definitions the given one refers to directly. Result: {\"items\": [{\"kind\", \"name\", \"hash\", \"index\", \"type\"}]}."
    )]
    async fn dependencies(
        &self,
        p: Parameters<tools::NameParams>,
    ) -> Result<CallToolResult, McpError> {
        self.run("dependencies", input(p)).await
    }

    #[tool(
        description = "Search current definitions by type: those whose type can be instantiated to the pattern, e.g. `(-> (List a) Int)`. Result: {\"items\": [{\"kind\", \"name\", \"hash\", \"index\", \"type\"}]}."
    )]
    async fn find(&self, p: Parameters<tools::FindParams>) -> Result<CallToolResult, McpError> {
        self.run("find", input(p)).await
    }

    #[tool(
        description = "List the current names (data types and definitions) with their types, optionally only those starting with a prefix. Result: {\"items\": [{\"kind\", \"name\", \"hash\", \"index\", \"type\"}]}."
    )]
    async fn ls(&self, p: Parameters<tools::LsParams>) -> Result<CallToolResult, McpError> {
        self.run("ls", input(p)).await
    }

    #[tool(
        description = "Show every change to what a name pointed at (define, update, rename), oldest first. Old versions can be viewed by the hashes shown. Result: {\"entries\": [{\"kind\", \"name\", \"old\", \"new\", \"cause\"}]}."
    )]
    async fn history(
        &self,
        p: Parameters<tools::HistoryParams>,
    ) -> Result<CallToolResult, McpError> {
        self.run("history", input(p)).await
    }

    #[tool(
        description = "Rename a data type (capitalised name) or definition (lowercase name). Hashes do not change; stored sources that mention the old name are rewritten. Result: {}."
    )]
    async fn rename(&self, p: Parameters<tools::RenameParams>) -> Result<CallToolResult, McpError> {
        self.run("rename", input(p)).await
    }

    #[tool(
        description = "List the definitions an `update` left broken (no longer type-checking, or with a changed type), with the reason. Fix each with `update`. Result: {\"items\": [{\"kind\", \"name\", \"reason\"}]}."
    )]
    async fn todo(&self) -> Result<CallToolResult, McpError> {
        self.run("todo", json!({})).await
    }

    #[tool(
        description = "Compile a definition of type (-> Unit Unit) and everything it uses into a native executable. Top-level splices are expanded first; a `quote` reachable at runtime is a `build.*` error. Result: {\"binary\": absolute path}."
    )]
    async fn build(&self, p: Parameters<tools::BuildParams>) -> Result<CallToolResult, McpError> {
        self.run("build", input(p)).await
    }
}

#[tool_handler(router = self.tool_router)]
impl ServerHandler for AlangServer {
    fn get_info(&self) -> ServerConfig {
        ServerConfig::new(ServerCapabilities::builder().enable_tools().build())
            .with_server_info(Implementation::new("alang", env!("CARGO_PKG_VERSION")))
            .with_instructions(INSTRUCTIONS)
    }
}

/// Serves MCP over stdio until the client disconnects.
pub async fn serve(path: PathBuf) -> Result<(), Box<dyn std::error::Error>> {
    let worker = Worker::open(path).map_err(|d| d.message)?;
    let service = AlangServer::new(worker)
        .serve(rmcp::transport::stdio())
        .await?;
    service.waiting().await?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_router_lists_every_tool() {
        let dir = std::env::temp_dir().join(format!("alang-mcp-server-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let s = AlangServer::new(Worker::open(dir.join("code.db")).unwrap());
        let mut names: Vec<String> = s
            .tool_router
            .list_all()
            .into_iter()
            .map(|t| t.name.to_string())
            .collect();
        names.sort();
        let mut want: Vec<String> = tools::TOOLS.iter().map(|s| s.to_string()).collect();
        want.sort();
        assert_eq!(names, want);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_instructions_fit() {
        assert!(INSTRUCTIONS.lines().count() <= 45);
    }
}
