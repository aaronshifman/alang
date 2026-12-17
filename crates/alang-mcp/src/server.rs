//! The MCP server: one rmcp tool per entry in [`tools::TOOLS`], each forwarding to the worker
//! through [`tools::route`]. Every tool replies with one text block holding
//! `{"ok": RESULT-or-null, "errors": [DIAGNOSTIC ...]}`; a reply with errors is marked `isError`.

use std::path::PathBuf;

use std::sync::{Arc, OnceLock};

use alang_interp::Halt;
use rmcp::{
    ErrorData as McpError, RoleServer, ServerHandler, ServiceExt,
    handler::server::{common::schema_for_input, router::tool::ToolRouter, tool::ToolCallContext},
    model::{
        CallToolRequestParams, CallToolResponse, CallToolResult, ContentBlock, Implementation,
        JsonObject, ServerCapabilities, ServerConfig,
    },
    schemars::JsonSchema,
    service::RequestContext,
    tool, tool_handler, tool_router,
};
use serde_json::{Value, json};

use crate::worker::{Reply, Worker};
use crate::{log, tools};

/// The server's introduction to alang, sent to the agent at initialisation. Every example in it
/// is defined or evaluated by `tests/server.rs`.
pub const INSTRUCTIONS: &str = r#"alang: a small, strictly typed functional language. Its code lives in a codebase (an image of hashed definitions), not in files; you read and change it only through these tools.

Syntax: canonical S-expressions, one way to write each construct, no precedence. `;` starts a comment (comments are not stored).
Top-level forms (for `define` and `update`):
  (data (List a) (Nil) (Cons a (List a)))                       ; a data type (std's is lib.std.list.List: (use std.list)): (data Name CTOR ...) or (data (Name a ...) CTOR ...)
  (data (Expr t) (Lit : (-> Int (Expr Int))) (IsZero : (-> (Expr Int) (Expr Bool))))   ; GADT: constructors with full signatures
  (def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))   ; type inferred
  (def inc : (-> Int Int) (fn (x) (+ x 1)))                        ; with a type annotation
  (def ev : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((IsZero x) (eq (ev x) 0)))))   ; a GADT match needs an annotation
Expressions:
  literals: 42  -7  1.5  #nan  #inf  #-inf  "text"  #x"00ff" (Bytes)  #\a  true  false  unit  #f"n = {(show n)}" (each {EXPR} is a String; {{ }} are braces; calls string-append)
  (let ((x 1) (y x)) y)  (letrec ((f (fn (n) (if (< n 1) 0 (f (- n 1)))))) (f 3))  (if (< 1 2) 1 0)  (the Int 5)  (do (println "a") 1)  (cond ((< x 0) -1) (else 1))  (->> xs (filter even?) (map inc)) = (map inc (filter even? xs)); sugar: error paths name the expansion (do = (let ((_ e) …) last), cond = nested if, else required)
  (match (Cons 1 (Nil)) ((Cons h _) h) ((Nil) 0))   ; patterns: _, a variable, a literal, (Ctor PAT ...)
  Constructors are always applied in parentheses: (Nil), (Cons 1 (Nil)). A bare Nil is an error.
  Functions are curried: (-> A B C) is (-> A (-> B C)), so ((fn (x y) (+ x y)) 1) is a function.
  Zero-argument forms mean a Unit argument: (fn () e) takes unit, (f) is (f unit), (-> R) is (-> Unit R).
Types: Int (63-bit) Float Bool Char String Bytes Unit (Array a) (Ref a) (Code a), your data types like (List a),
  functions (-> A B R), and prenex (forall (a b) T). There are no type classes.
Effects: a function type ends in a row of what calling it may do: println : (-> String (! [io exn] Unit)). Rows are inferred; [] means pure, and a pure arrow shows no `!`: inc above is (-> Int Int).
  A row variable that occurs once in a type is not shown; a shared one passes effects through: (fn (f x) (f x)) : (forall (a b e) (-> (-> a (! e b)) a (! e b))). Labels: io (console, files, env, exit, wall-ms, random-seed),
  st (ref, array-*), exn (panic, / %, bad indices), div (may not terminate), async (scope, tasks, chans, mutex, sleep, now-ms). In annotations an arrow without ! constrains nothing (in a data field: every effect, so calling a stored function has them all; write (! [] B) on fields that hold pure functions); (! [] B) is pure, (! [io] B) at most io, (! [io | e] B) io plus the row e (declared in the forall).
  div: recursion is total only when every recursive call passes a strict subterm of a parameter (a variable bound by matching on it), as in length. Other recursion (partial, passed as a value, inside a nested fn) adds div: (def down (fn (n) (if (<= n 0) 0 (down (- n 1))))) : (-> Int (! [div] Int)).
  So do reading a function, or a value of a type variable, out of a Ref/Array/Chan/Task/Mutex, and matching a type that appears in a function's argument in its own fields, e.g. (data Bad (Bad (-> Bad Int))). If down terminates, (assume-total down) removes its div: a stored `assumption` item, re-affirmed by define/update, lockable by a human like a property, ignored once down changes (todo: effect.assumption_stale); `assumptions` lists them, `unassume` removes one.
Prelude data types (always defined; their names can't be reused in any namespace):
  (Option a): (None) (Some a)     (Either a b): (Left a) (Right b)     (Pair a b): (Pair a b)
  (Result a b): (Ok a) (Err b)    FileInfo: (FileInfo size is-dir mtime-ms)    IoError: (NotFound) (PermissionDenied) (AlreadyExists) (IsDirectory) (Other String)
Staging: (quote e) has type (Code T) when e : T. (splice c) inserts the code c inside a quote; a def whose
  whole body is (splice e) is expanded before it runs, at eval time and at build time; a splice may not do io (`splice.io`): to see what one generates, `view` its definition (`expanded`), eval its argument expression (Code prints as (quote …)), or step through it with debug_start. Example:
  (def two (quote 2))   (def four (splice (quote (+ (splice two) (splice two)))))   ; four evaluates to 4
Builtins: + - * / % < <= > >= (Int); +. -. *. /. <. <=. >. >=. (Float); int->float float->int not; eq compare hash show (any type without functions in it, except inside a canonical-via type, which is judged by its canonical view; a Ref/Array cycle: show prints <cycle>, the others fault eval.cyclic_value); string-append string-length string-char-at
  substring char->int int->char char->string; array-new array-length array-get array-set! array-push!; ref ref-get ref-set!; print println eprint eprintln (println/eprintln add a newline) exit panic;
  Float: math (IEEE NaN/inf outside the domain; round is half away from zero) sqrt floor ceil round trunc exp log log2 log10 sin cos tan asin acos atan atan2, powf (Float power; std's int.pow is Int power, an Option), is-nan is-infinite is-finite; string->float : (-> String (Option Float)) reads -?D+(.D+)?([eE][+-]?D+)?, nan, inf, -inf; show prints #nan #inf #-inf; eq/compare/hash see every NaN as one value, after #inf. Bits (63-bit two's-complement Int): bit-and bit-or bit-xor bit-not bit-count, (shift-left k x) (x shifted by k; wraps like *) shift-right (arithmetic) shift-right-logical; a shift amount outside 0..=62 faults int.bad_shift. Bytes (immutable; may cross tasks): bytes-length, (bytes-get i b) (a byte 0..=255), (bytes-slice start end b) (end exclusive), bytes-append, string->bytes (UTF-8), bytes->string : (-> Bytes (Option String)) (None unless valid UTF-8), bytes-from-array : (-> (Array Int) (! [st exn] Bytes)) (an element outside 0..=255 faults eval.bad_byte), bytes-to-array, read-file-bytes/write-file-bytes below; a bad index (bytes-get) or range (bytes-slice) faults eval.index_out_of_bounds. Seed: random-seed : (-> Unit (! [io] Int)) reads 63 bits of OS entropy; properties may not do io, so generate seeds in properties: take the seed as a generated argument, (fn (seed …) …), and pass it to std.random's random-from-seed (or take a std.random Gen as the argument).
  read-line : (-> Unit (! [io exn] (Option String))); read-file : (-> String (! [io exn] (Result String IoError))); write-file append-file : (-> String String (! [io exn] (Result Unit IoError))) (text, then path);
  read-file-bytes : (-> String (! [io exn] (Result Bytes IoError))) and write-file-bytes : (-> Bytes String (! [io exn] (Result Unit IoError))) are read-file and write-file without UTF-8; list-dir : (-> String (! [io exn] (Result (Array String) IoError)));
  file-info : (-> String (! [io exn] (Result FileInfo IoError))); real-path : (-> String (! [io exn] (Result String IoError))) (canonical absolute path, symlinks resolved; the file must exist); sleep : (-> Int (! [exn async] Unit)) (ms); now-ms : (-> Unit (! [async] Int)); wall-ms : (-> Unit (! [io] Int));
  args : (-> Unit (! [io] (Array String))) (the program's arguments, without its name); env-var : (-> String (! [io exn] (Option String))); cwd : (-> Unit (! [io exn] String)). In eval, read-line returns (None), and eprint output comes back as `stderr`. eval/debug files (real-path too, on its input and its result): only under the codebase's directory, and never write the codebase, its log or an export ((Err (Other "not allowed")), note fs.not_allowed; alang serve --allow-fs lifts the directory limit).
Concurrency (native builds run it on all cores): types Task Scope Chan Mutex; (scope (fn (s) body)) returns body's value once every
  task spawned into s has ended; spawn : (-> (-> Unit (! e a)) Scope (! [exn async | e] (Task a))); await; cancel; yield; timeout : (-> Int (-> Unit (! e a)) (! [exn async | e] (Option a)));
  race f g gives (Either a b); catch-fault : (-> (-> Unit (! [exn | e] a)) (! e (Result a (Pair String String)))) runs f on this task: a fault is (Err (Pair code message)), with the fault's own code (e.g. "eval.panic"), not cancellation, stack overflow, deadlock, budgets, exit or internal; within ms f is timeout on this task (f may hold Ref/Array; ms <= 0 has already expired: f stops at its first yield point, unlike timeout 0, which f finishing by the deadline beats); chan n, send v ch, recv ch ((None) once closed and empty), close; mutex v and (with-mutex (fn (x) (Pair new-x result)) m). Values crossing tasks can't hold Ref/Array. eval's clock is virtual (sleep doesn't wait; time passes only when every task waits) unless `clock: "real"`; `seed` (an integer) picks the interleaving.
Net (TCP; protocols in std): types Conn Listener (identity-only: eq/compare/hash/show refuse them; a socket closes on its last drop, or early with tcp-close/listener-close, then (Closed)), prelude NetError: (Refused) (Reset) (Unreachable) (HostNotFound) (AddrInUse) (NotAllowed) (Closed) (Busy) (NetOther m). net-resolve host, tcp-connect host port, tcp-listen host port (port 0: the OS picks one, see listener-addr; a port outside 0..=65535 faults net.bad_port), tcp-accept, tcp-read n c (up to n bytes, n in 1..=1048576 else net.bad_size; empty Bytes = EOF), tcp-write bytes c, tcp-shutdown (ends writing) are (! [io exn] (Result _ NetError)) yield points; tcp-close listener-close listener-addr, conn-addrs (Pair local peer) are [io]. Conn writes run one at a time, start to finish: another writer, or a read or accept while another is parked, gets (Busy). MCP eval and debug resolve, connect and listen only on loopback (listen on 127.0.0.1, not 0.0.0.0): a name's other addresses are dropped, none left is (NotAllowed), and a run's first refusal adds note net.not_allowed, unless the server runs `alang serve --allow-net` (CLI eval/debug and builds are open). TLS: (tls-connect name extra-ca conn) gives (Result TlsConn TlsError) (extra-ca: (Option Bytes), PEM CAs; a closed or busy Conn is (TlsNet (Closed)) or (TlsNet (Busy)), left as it was), prelude TlsError: (TlsNet e) (BadCert m) (NameMismatch m) (Expired) (UntrustedRoot) (Handshake m); tls-read n t, tls-write bytes t, tls-close, tls-info (Pair version alpn) like tcp-*; after the handshake a failure is a sticky (NetOther "tls: …"); trust = OS store + optional PEM CAs, no insecure mode. std.net: Stream (NetPlain c) (NetTls t), stream-read n s, stream-write bytes s, stream-close s; addr-parse addr-show; (reader s), then reader-line-max max r and reader-until-max delim max r give (Result Piece NetError), Piece (NetGot b) (NetEof) (NetTooLong); reader-line r, reader-until delim r, reader-exact n r give (Result (Option Bytes) NetError) and are unbounded; reader-rest r; write-string text s; connect-within ms host port, tls-connect-within ms extra-ca host port (a Stream); serve handler l runs a task per conn, closing it when handler returns: spawn it; listener-close l ends it with (Ok unit) once handlers finish. std.http fetches http and https: get url-string client, post url-string content-type body client, request (HttpRequest method url headers body) client (url from url-parse) give (Result (HttpResponse status reason headers body) HttpError), Ok for any final status; HttpError: (Net e) (Tls e) (BadUrl) (UnsupportedScheme) (InsecureRedirect) (BadResponse m) (TooLarge) (TooManyRedirects) (BadRequest why). (client-new) is (client-with (None) 5 16777216 4): extra-ca max-redirects max-body pool-per-host (keep-alive); redirects follow Fetch (credentials dropped across origins; https to http is (InsecureRedirect)); before sending, an unparsable URL is (BadUrl), another scheme:// (UnsupportedScheme), a bad method, header or hand-built Url (BadRequest why); no timeout. std.http serves too: srv = (http-serve server-defaults app l); run server-run srv in a spawned task, end it with (server-stop grace srv); app = (router-handler (routes (Cons (route-get "/u/:id" (fn (req) (text 200 (unwrap-or "" (req-param "id" req))))) (Nil)))), middleware ((wrap recover (timeout-each ms)) app), (json code j) (json-body req); effect style: (http-handler (fn (req) …)) handles Respond: (set-status c) (set-header k v) (write b) (write-text s) (finish), the first write sends the head, then each write streams; `notes` lib.std.http.http-handler; (http-test req app) gives response bytes, no socket; `notes` lib.std.http.http-serve.
Handlers: (effect (State s) (get : (-> s)) (put : (-> s Unit))) declares operations that add the label (State s) to a row; (handle BODY (get (k) (k 0)) (put (v k) (k unit)) (return (x) x)) runs BODY with one clause per operation (missing, extra or duplicate: type.handler_ops; return is optional); k resumes the rest of BODY at most once (eval.resumed_twice) under the same handler (deep). Only declared effects are handled, not io/st/exn/div/async. main, eval/debug expressions, properties, CAFs and spawn/timeout/race thunks may not leave one unhandled (type.unhandled_effect); scope, with-mutex, within and catch-fault callbacks may. Effects may end with laws (effect.law_effects): (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v))))); (conforms with-memory-store Store) checks model handlers for specs: with-memory-store/put-get.
Namespaces: names may be dotted (geo.area); a data type's constructors share its namespace (geo.Shape, geo.Circle). Start a define, eval or typeof source with (namespace geo)
  to define and look up names in geo, and (use util) to also search util; in update, (namespace …) is optional and must match the name. A bare name tries the batch's namespace,
  then each use, then the exact name, then builtins, then the one name ending in .NAME (`resolve.ambiguous` lists the choices). A name with an `internal` segment (geo.internal.helper)
  is private to geo. Tools that take a name (view, update, rename, dependents, history, check, build's main) need full names, e.g. geo.area (`notes` also takes a unique short name); view, context, dependents, dependencies, history take a hash prefix as results show it: 8+ hex, 64 with `full_hashes: true`.
Libraries: `libs` lists them; `lib_install`/`lib_upgrade`/`lib_remove` manage them (bundle `builtin` = the std this server embeds; every new image has it). Names under lib.NAME are read-only (`lib.read_only`); lib.NAME.lib.… are hidden from short names. After `lib_upgrade` or a reinstall, fix `todo` (`lib.upgraded`, `lib.installed`, `lib.removed`).
  std (lib.std): list option result string char int map set array path fs (effect Fs: with-real-fs, with-memory-fs) json random queue heap float bytes fmt regex hashmap hashtrie task net http. Start a source with (use std.list) etc., then call map, fold, sort, split, map-get, json-parse, regex-find, hm-put…; argument order, builtins and std alike: an operation on a value takes that value last; functions and configuration come first; math and comparison operators and symmetric combiners keep their natural order: (take n xs) (map-put k v m) (split sep s) (send v ch) (spawn f s) (substring start end s), but (- a b) (string-append a b) (append xs ys); an unknown name std has gets a hint naming it. `ls` with namespace lib.std.list lists a module, `notes` explains a name (`ls`/`find` hide libraries and internal names unless given `namespace` or include_libs; library internals need `kinds`).

Workflow:
  1. `define` new data types and definitions (one or more forms; they may refer to each other).
     Specs first, always with the type (`spec NAME : TYPE`): (spec sort : (-> (List Int) (List Int)) (prop sorted (fn (xs) (sorted? (sort xs))))); (requires NAME (fn (args) cond)) in a spec: callers must ensure it; props are checked only where it holds
     states sort's type and properties before sort exists; (law name (fn (x ...) BOOL)) relates several defs; (refines name F M [via ABS] [when INV]) states that F agrees with the model M (via maps F's representation where types differ, when filters inputs).
     Properties run on generated inputs (type variables at Int; Floats include #nan #inf -0.0 subnormals and huge values, so guard float laws, e.g. (if (is-finite x) BODY true)) and may not do io, use st where a generated input can hold a Ref/Array, or share a top-level Ref (spec.effectful_property: test the pure core, build state inside); options after a data head, (data (Map k v) (opaque) (generate-via map-from-list) (canonical-via map-to-list) CTOR ...), name pure functions in its namespace (or its `internal` ones): an `(opaque)` type's constructors are usable only there (elsewhere `resolve.opaque_ctor`, whose hint lists its API); its generated inputs come from its `(generate-via f)` (Map and Set inputs are valid; an opaque input without one is check.ungeneratable), and `eq`/`compare`/`hash`/`show` see its `(canonical-via g)` view (maps with the same bindings are equal and print as `(map-from-list …)`); define/update report `checks`, failures shrink to a counterexample and go to `todo`. Each result's `evidence`: example (no inputs) < sampled < exhaustive (to size `bound`; `complete`: every input there is) < proved (`prove:true`; needs z3; Int/Bool/Char/data, known fn args, may use assume-total, modular via callees' proved props; top-level opaque inputs via generate-via; no eq/compare/hash/show at types holding canonical-via ones).
     Locked properties (view shows lock) state a human's intent: you cannot change or remove them, only add new ones; a helper change marks them drifted for the human.
  2. `eval` expressions against them, e.g. (length (Cons 1 (Nil))) or (ev (IsZero (Lit 0))); `typeof` checks without running.
     `timeout_ms` raises eval's time budget (see eval). Source over 1 MiB is refused (`mcp.too_large`).
  3. `update` a name with a new form (a spec: `update {name: TARGET, source: (spec TARGET ...)}`). Dependents are re-checked; those that break go to `todo` (eval runs the old code with `eval.stale`; build refuses), those whose effect rows grow move too; `dry_run: true` (define/update/fill/patch) replies the same and changes nothing. Holes: ? or ?name = unwritten code; todo/view show its type and fills; `fill` fills it; eval.hole if run. `patch {name, path, source, at?}` replaces the expression at an error's path, then is an `update` (at: the hash you viewed; patch.stale if changed).
  4. `build` a program's entry point, a definition of type (-> Unit Unit) such as (def main (fn () (println "hello"))), into a native executable.
  5. Debug: `debug_start {expr}` (or {replay: {property}}: re-run its failed check) pauses at the first expression; `debug_step` mode step/next/finish/continue; `debug_break {path, when?}` (any node path, server-wide; `debug_breaks`, `debug_unbreak`); `debug_frames` (tasks' frames and locals); locals and `finish`'s `returned` print raw, debug_eval and a run's final value canonical-via, as eval;
     `debug_eval {frame, expr}` (pure); `debug_watch {expr, index?}` (pause when a held Ref or Array changes; `debug_unwatch`); `debug_end`; `debug_snapshot`/`debug_rewind`/`debug_fork`/`debug_redefine` rewind, branch or patch a paused session (see their descriptions). Faults (eval too) give their location and a backtrace. Any codebase change makes open sessions stale (`debug.stale`).
  Explore with `ls`, `view`, `find` (by type or name, builtins included, or note text with docs: true), `dependents`, `dependencies`, `context` (a name's type, dependencies, dependents with todo reasons, check and lock state; no source), `history`; `rename` renames, `rename_namespace` moves a namespace; `check` runs uncached checks (`exhaustive: true` on properties you rely on). In libraries, `ls`/`find` skip specs, laws and internal names and say how many; `kinds` lists them.
Notes: `note_add` attaches notes (rationale, invariants, gotchas) to a definition or type (hidden; `notes` reads them; stale once the name or a dependency changes, then `note_edit`).
Every tool returns one JSON text: {"ok": RESULT or null, "errors": [...]}. Each error is structured:
  {"code": "type.mismatch", "message": ..., "path": "length/body/fn-body/arm[1]/rhs", "expected": ..., "actual": ..., "hint": ...}
  Codes are stable and namespaced by phase (parse.*, resolve.*, type.*, store.*, check.*, spec.*, refines.*, effect.*, eval.*, int.*, task.*, net.*, debug.*, build.*, patch.*, mcp.*, internal). Paths locate the error in the definition's syntax tree; a reader error (unbalanced parens, a bad literal) has "line" and "column" (from 1, column in chars) and "offset" (bytes from 0) into the source text instead. A failed call changes nothing. An error or todo entry may carry "fix": {"edit": {offset, length, replace_with}} (byte offsets; splice into the source you sent) or {"patch": {...}} (pass to `patch` as is)."#;

/// The sentence on `dry_run` that ends `define`'s, `update`'s, `fill`'s and `patch`'s descriptions
/// (W1a, W1b).
macro_rules! dry_run_note {
    () => {
        " With `dry_run: true` it does all of this, checks included, and replies the same plus \"dry_run\": true, but keeps nothing: the codebase is unchanged and open debug sessions stay usable; an error is the one the real call would give."
    };
}

/// The note on ordering that ends the description of every tool answered on the worker.
macro_rules! one_at_a_time {
    () => {
        " Calls are processed one at a time; pipelined requests may run in any order, so wait for each reply before sending the next."
    };
}

/// The note on ordering that ends the description of a tool that runs off the worker (C5 plan).
macro_rules! off_the_queue {
    () => {
        " It runs off the queue: other calls proceed meanwhile, and it sees the codebase as of its arrival (a later change doesn't alter a run in progress; it does make an open debug session stale). Cancelling the request stops its run (a debug step or eval pauses the session instead, still usable; a cancelled `debug_start` ends its session)."
    };
}

#[derive(Clone)]
pub struct AlangServer {
    worker: Worker,
    tool_router: ToolRouter<Self>,
    /// This connection's id in the interaction log (BM1).
    session: Arc<str>,
    /// The client's `clientInfo`, from the first call's request `_meta` or initialize (BM1, DX1).
    client: Arc<OnceLock<Value>>,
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

/// The published input schema for a tool whose arguments are `T`. Tools take their arguments
/// as a raw JSON object, so that `route` (not rmcp) parses them: bad arguments then come back
/// as `mcp.bad_params` in the usual body, and are logged.
fn schema<T: JsonSchema + 'static>() -> Arc<JsonObject> {
    schema_for_input::<T>().unwrap_or_else(|e| panic!("bad input schema: {e}"))
}

/// Aborts its task when dropped.
struct AbortOnDrop(tokio::task::JoinHandle<()>);

impl Drop for AbortOnDrop {
    fn drop(&mut self) {
        self.0.abort();
    }
}

#[tool_router(router = tool_router)]
impl AlangServer {
    pub fn new(worker: Worker) -> Self {
        AlangServer {
            worker,
            tool_router: Self::tool_router(),
            session: log::new_session().into(),
            client: Default::default(),
        }
    }

    async fn run(&self, tool: &str, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run_with(tool, args, Halt::new()).await
    }

    /// `run` for a tool that honours cancellation (C5 plan, A4): rmcp cancels the request
    /// context's `ct` on `notifications/cancelled` for this request, and that halts the run.
    /// rmcp then drops the reply; the log still records it.
    async fn run_cancellable(
        &self,
        tool: &str,
        args: JsonObject,
        cx: RequestContext<RoleServer>,
    ) -> Result<CallToolResult, McpError> {
        let halt = Halt::new();
        let (h, ct) = (halt.clone(), cx.ct.clone());
        // Aborted when this future ends, or is dropped. The order is load-bearing: rmcp cancels
        // a request's `ct` whenever it sends that request's response (a successful one too), so
        // the watcher must be gone (dropping `_watch`) before the reply is returned. Otherwise
        // the halt would be requested after a normal reply, and `debug_start`'s session would
        // be retired as cancelled at the next debug call (`Open.start_halt` in debug.rs).
        let _watch = AbortOnDrop(tokio::spawn(async move {
            ct.cancelled().await;
            h.request();
        }));
        self.run_with(tool, args, halt).await
    }

    async fn run_with(
        &self,
        tool: &str,
        args: JsonObject,
        halt: Halt,
    ) -> Result<CallToolResult, McpError> {
        let tool = tool.to_string();
        let input = Value::Object(args);
        let meta = log::Meta {
            session: Some(self.session.to_string()),
            client: self.client.get().cloned(),
        };
        Ok(reply(
            self.worker
                .request(move |st| {
                    st.log_meta = meta;
                    tools::route(st, &tool, input, halt)
                })
                .await,
        ))
    }

    #[tool(
        description = concat!("Add new data types and definitions: one or more top-level forms, `(data …)`, `(effect …)` (it may end with laws, `(law NAME (fn (args) BOOL))`, over only its own operations, else `effect.law_effects`; they never run on their own), `(def …)`, `(spec …)` (rows `(prop NAME (fn (args) BOOL))` and `(requires NAME (fn (args) cond))`, a precondition: props that call the spec's subject on their own inputs are checked only where it holds, and callers must ensure it), `(law …)`, `(refines …)`, `(conforms HANDLER EFFECT)` (checks the handler, e.g. `(-> (-> Unit (! [E | e] a)) (! e a))`, against each of the effect's laws as a law row `HANDLER/LAW`, kept in step when either changes; `(conforms H E L)` names one law; a spec may run its subject under such a model handler, so the property stays pure) or `(assume-total NAME)` (a claim that the existing definition NAME terminates: it removes `div` from NAME's row; defining it again re-affirms it), all with new names. They may refer to each other and to existing definitions. Either every form is added or, if any is invalid or a name exists, nothing is. A failed define changes nothing; a later `resolve.unknown_var` for one of its names says so. Properties made stale are then checked (statuses as in `check`); a checker error never fails the define, it shows as an `unchecked` entry. Result: {\"items\": [{\"kind\": \"data\"|\"effect\"|\"term\"|\"spec\"|\"law\"|\"assumption\", \"name\", \"hash\", \"index\"?, \"type\", \"effects_inferred\"?: true (an annotated arrow without ! got its row from inference)}], \"checks\": [...], \"refines\"?: [{\"law\", \"mapped\": [\"argument N\"|\"result\"]}], \"warnings\"?: [{code, message, path, hint, severity}] (e.g. effect.main_unhandled: a main that build and eval would refuse), \"todo\"?: [{\"kind\", \"name\", \"reason\", \"holes\"?}] (names stored with typed holes, or reaching one; see `fill`)}.", dry_run_note!(), one_at_a_time!()),
        input_schema = schema::<tools::DefineParams>()
    )]
    async fn define(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("define", args).await
    }

    #[tool(
        description = concat!("Replace an existing data type, effect, definition, spec or law (including a `(refines …)`) by name with one new form; `(assume-total NAME)` re-affirms NAME's existing assumption for its current version. Dependents are re-checked against it and moved to the new version; those that no longer type-check, or whose type changes other than in its effect rows, go on the todo list; callers whose rows grow (a function that now prints) move. A `handle` that no longer has one clause per operation of a changed effect goes to todo (`type.handler_ops`, naming the operation). Changing an effect's laws, or a handler, re-syncs its conformance rows (`HANDLER/LAW`): one that no longer elaborates goes to todo. Locked spec properties and laws are refused with `spec.locked`; an assumption about a changed definition goes to todo (`effect.assumption_stale`) and no longer applies. Result: {\"moved\": [{\"kind\", \"name\", \"old\", \"new\", \"old_type\"?, \"new_type\"? (both, when the definition's own type changed), \"effects_inferred\"?: true (as in define)}], \"todo\": [{\"kind\", \"name\", \"reason\", \"holes\"? (as in `todo`)}], \"checks\": [...], \"refines\"?: [{\"law\", \"mapped\"}], \"warnings\"?: [{code, message, path, hint, severity}] (as in define, for the updated main or one it moved)}.", dry_run_note!(), one_at_a_time!()),
        input_schema = schema::<tools::UpdateParams>()
    )]
    async fn update(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("update", args).await
    }

    #[tool(
        description = concat!("Replace a typed hole in a definition with an expression. A hole, `?` or `?name`, stands for code not yet written: it type-checks as whatever its place needs, and the definition is stored but sits in `todo` (`type.hole`; its dependents: `type.hole_dependency`), where `todo` and `view` give each hole's number, expected type, effects, locals and candidate fills. Example: after (def inc : (-> Int Int) (fn (x) (+ x ?))), fill {name: \"inc\", hole: \"1\", source: \"1\"}. `hole` is a number (`1` or `?1`) or a name (`acc` or `?acc`); a named hole is replaced everywhere it occurs, and the fill may hold holes itself. The definition is then re-checked as `update` re-checks it, with the same reply as `update`; filling the last hole takes the definition and its dependents out of `todo`. A hole that is reached at run time faults with `eval.hole`, and `build` refuses one (`build.has_holes`). Result: as `update`'s.", dry_run_note!(), one_at_a_time!()),
        input_schema = schema::<tools::FillParams>()
    )]
    async fn fill(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("fill", args).await
    }

    #[tool(
        description = concat!(
            "Replace the expression at a node path in a definition or law with a new one, then \
             update it. `path` is as errors and `debug_frames` print it (e.g. \
             `area/body/fn-body/arm[1]/rhs`); `source` is one expression written as in `view` \
             (holes allowed); `at` (optional) is the hash `view` or `context` showed, refused \
             with `patch.stale` if the name has changed since (`patch.bad_at` if it is not a \
             hash prefix as results print one). A path that names no expression \
             is `patch.bad_path`, listing the steps valid where it stopped. An error's \
             `fix: {\"patch\": {...}}` is these arguments. Locks and read-only libraries refuse \
             it as `update`. Result: as `update`'s.",
            dry_run_note!(),
            one_at_a_time!()
        ),
        input_schema = schema::<tools::PatchParams>()
    )]
    async fn patch(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("patch", args).await
    }

    #[tool(
        description = concat!("Type-check and run an expression against the current definitions, in the interpreter, with budgets: `max_steps` (default and maximum 1000000000) and `timeout_ms` (default 5000, at most 60000), a heap of about 50000000 words, and 1 MiB of captured output (the rest is dropped, with a marker); a printed value past 1 MiB is cut the same way, its marker giving the full length. `seed` (an integer, default 0) picks the scheduler's interleaving of spawned tasks, reproducibly; `clock` is `virtual` (default: `sleep` costs no time) or `real`. Result: {\"value\": printed value, \"type\", \"stdout\", \"notes\"?}, or {\"exit_code\", \"type\", \"stdout\", \"notes\"?} if it called `exit`, with {\"seed\": \"<digits>\"} when one was given. Networking is loopback-only unless the server runs with `--allow-net`; the first refusal adds a `net.not_allowed` note to `notes`. File builtins see only the codebase's directory tree (relative paths resolve against the server's cwd when it is inside, else the directory, which `cwd` returns) and never write the codebase, its log or an export: `(Err (Other \"not allowed\"))` with an `fs.not_allowed` note; `--allow-fs` lifts the directory limit. The log line of a call that read an env var is redacted. A splice that would perform io is refused with `splice.io`. An expression that may perform a declared effect outside any `handle` is refused before it runs (`type.unhandled_effect`), except std's `Fs`, which eval handles itself with `with-real-fs` (the file rules above apply). A runtime fault is an `eval.*` error (resuming a continuation twice: `eval.resumed_twice`). Code it reaches that sits in `todo` runs as stored, with one `eval.stale` note per name. Past 2 × the eval slots + 8 runs waiting for a slot (ALANG_EVAL_THREADS, default min(4, cores)), a new eval, check or debug call is refused with `mcp.busy`: retry once some have replied.", off_the_queue!()),
        input_schema = schema::<tools::EvalParams>()
    )]
    async fn eval(
        &self,
        args: JsonObject,
        cx: RequestContext<RoleServer>,
    ) -> Result<CallToolResult, McpError> {
        self.run_cancellable("eval", args, cx).await
    }

    #[tool(
        name = "typeof",
        description = concat!("Type-check an expression against the current definitions without running it. The type is that of what eval runs: an expression leaving only std's `Fs` unhandled is typed wrapped in `with-real-fs`. Result: {\"type\"}, e.g. {\"type\": \"(forall (a) (-> a a))\"}, plus `notes` with an `eval.stale` note per `todo` name the expression reaches.", one_at_a_time!()),
        input_schema = schema::<tools::TypeofParams>()
    )]
    async fn type_of(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("typeof", args).await
    }

    #[tool(
        description = concat!("Show a data type, effect or definition: its source and its item (a data type's options, `(opaque)`, `(generate-via f)` and `(canonical-via g)`, are in its source, and its item's `type` is its head with full names, then those options with names relative to its namespace). A definition's name shows the term, not its (assume-total NAME) claim; `assumptions` gives a claim's stale and lock state (viewing the claim's own hash, from `ls`, shows its lock too). A namespaced name is shown under a `(namespace …)` header with short names. A definition with a spec also gets \"spec\": {\"source\", \"checks\"} (cached results, with evidence); a law gets \"checks\". An effect with laws gets \"laws\": [{\"name\", \"source\"}] and \"conformances\": [{\"handler\", \"law\", \"status\"}] (cached status, as `ls` shows it); a handler with conformance rows gets \"conforms\": [{\"effect\", \"law\", \"status\"}]. A locked spec property, law or assumption also gets \"lock\": {\"state\": \"locked\"|\"drifted\", \"approved_source\", \"moved_helpers\", \"helpers_unknown\"? (true when the approved version is not in this codebase, as after an import; moved_helpers is then empty)}, and a definition with a spec gets \"spec.locks\": [{\"property\", ...the same}]. A definition whose body is (splice e) also gets \"expanded\": the source of the code it generates, with full names (expanded now if need be, within eval's default budget), or \"expanded_error\": {\"code\", \"message\"} if it cannot be expanded. If the name has notes, `notes` holds a one-line summary like \"; notes: 2 (1 stale), 412 chars\"; read them with the `notes` tool. Result: {\"item\": {\"kind\", \"name\", \"hash\", \"index\"?, \"type\", \"notes\"?}, \"source\", \"spec\"?: {\"source\", \"checks\", \"locks\"}, \"checks\"?, \"laws\"?, \"conformances\"?, \"conforms\"?, \"lock\"?, \"notes\"?, \"expanded\"?, \"expanded_error\"?, \"holes\"?: [hole report, as in `todo`; spans in this source]}.", one_at_a_time!()),
        input_schema = schema::<tools::NameParams>()
    )]
    async fn view(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("view", args).await
    }

    #[tool(
        description = concat!("List the current data types and definitions that refer directly to the given one. Result: {\"items\": [{\"kind\", \"name\", \"hash\", \"index\"?, \"type\"}]}.", one_at_a_time!()),
        input_schema = schema::<tools::NameParams>()
    )]
    async fn dependents(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("dependents", args).await
    }

    #[tool(
        description = concat!("List the data types and definitions the given one refers to directly. Result: {\"items\": [{\"kind\", \"name\", \"hash\", \"index\"?, \"type\"}]}.", one_at_a_time!()),
        input_schema = schema::<tools::NameParams>()
    )]
    async fn dependencies(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("dependencies", args).await
    }

    #[tool(
        description = concat!("Summarise one data type, effect, definition, spec row or law without its source: its kind, hash, type (a definition's with its effect row), todo reason, note and hole counts, the members it refers to directly (with types) and those that refer to it (each with its todo reason), and for a definition its spec's status (`none`, `unchecked`, `checked`, `failing`) with each property's status, proof status and lock, the laws and `(refines …)` laws that use it, and its `(assume-total NAME)` claim (a spec row or law: its own result). It runs and changes nothing. `name` is a current name or a hash prefix as results show it. Each list holds at most 50 entries, then \"more\": N. Result: {\"kind\", \"name\", \"hash\", \"index\"?, \"type\", \"notes\", \"holes\", \"todo\"?, \"dependencies\": {\"items\": [{\"kind\", \"name\", \"hash\", \"index\"?, \"type\"}], \"more\"?}, \"dependents\": {\"items\": [{\"kind\", \"name\", \"todo\"?}], \"more\"?}, \"specs\"?: {\"status\", \"properties\": {\"items\": [{\"name\", \"status\", \"proof\"?, \"lock\"?}], \"more\"?}, \"laws\": {\"items\": [NAME], \"more\"?}, \"refines\": {\"items\": [NAME], \"more\"?}, \"assume_total\"?: {\"stale\", \"lock\"?}}, \"lock\"? (a spec row's or law's own)}.", one_at_a_time!()),
        input_schema = schema::<tools::NameParams>()
    )]
    async fn context(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("context", args).await
    }

    #[tool(
        description = concat!("Search current definitions by type or by name: a pattern in parentheses, e.g. `(-> (List a) Int)`, is a type search (the definitions whose type can be instantiated to it); a bare word is a name search (every current name containing it, case-sensitive; these items have `\"matched\": \"name\"`), and a bare capitalised type name such as `Int` searches both, type matches first. Builtins that match (by type or name) are listed under `builtins` (no hash; none when `namespace` is given). With `docs: true`, search the note text of every current name (data types included) for the pattern instead (case-sensitive); each match lists `matched_notes` ids, not the text. A type or name search hides what `ls` hides (names under `lib.` and `lib.NAME.lib.…`, and `internal` names), with the same `namespace` and `include_libs` filters; a pattern starting with `lib.` includes libraries. A docs search is not filtered. `kinds` and `hidden` as in `ls`; without `include_libs`, `hidden` also counts matches in libraries. Result: {\"items\": [{\"kind\", \"name\", \"hash\", \"index\"?, \"type\", \"notes\"?, \"matched_notes\"?, \"matched\"?}], \"builtins\"?: [{\"name\", \"type\", \"matched\"?}], \"hidden\"?}.", one_at_a_time!()),
        input_schema = schema::<tools::FindParams>()
    )]
    async fn find(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("find", args).await
    }

    #[tool(
        description = concat!("List the current names (data types, effects and definitions) with their types (an effect's is `effect (State s)`; a data type's is its head with full names, then its options with names relative to its namespace, e.g. `(lib.std.map.Map a b) (opaque) (generate-via map-from-list) (canonical-via map-to-list)`), optionally only those starting with a prefix. Hidden by default: names under `lib.` (`include_libs: true` or a prefix starting with `lib.` shows them), a library's own dependencies (`lib.NAME.lib.…`), and `internal` names; `namespace` lists only the names in that namespace, at any depth, and inside an internal namespace its hidden names too (in a library, `kinds` lists them). A name with notes has a `notes` count. A spec property or law has `check`, its cached status with evidence, e.g. \"passed (exhaustive ≤4)\"; a spec's requires row has `check: \"precondition\"` and an effect's law (`EFFECT/LAW`) `check: \"effect law\"` (neither is run itself; a conformance row `HANDLER/LAW` runs an effect law). Under `lib.`, specs, laws, assumptions and internal names are not listed: `hidden` says how many, and `kinds` (e.g. [\"spec\", \"law\", \"internal\"]) lists exactly the kinds you name. A broad prefix such as `lib.std.` (two segments or fewer) gives `namespaces`, each library namespace with its item count; ls its prefix (`lib.std.list.`) to list it. Result: {\"items\": [{\"kind\", \"name\", \"hash\", \"index\"?, \"type\", \"notes\"?, \"check\"?}], \"namespaces\"?: [{\"name\", \"items\"}], \"hidden\"?}.", one_at_a_time!()),
        input_schema = schema::<tools::LsParams>()
    )]
    async fn ls(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("ls", args).await
    }

    #[tool(
        description = concat!("Show every change to what a name pointed at (define, update, rename), oldest first. Old versions can be viewed by the hashes shown. A hash prefix (8+ hex, `#prefix`, `prefix:N`) gives the history of its member's current name (`store.not_found` if it has none). A name that was never bound is `store.not_found`. Result: {\"entries\": [{\"kind\", \"name\", \"old\", \"new\", \"cause\"}]}.", one_at_a_time!()),
        input_schema = schema::<tools::HistoryParams>()
    )]
    async fn history(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("history", args).await
    }

    #[tool(
        description = concat!("Rename a data type, effect or definition. The kind is `kind` (`term`, `data` or `effect`) if given, else it comes from the name's last segment: capitalised (`geo.Shape`) is a data type or an effect, anything else a definition. A data type can only be renamed within its namespace (its constructors live there); use `rename_namespace` to move it. An effect may move: its operations move with it. Hashes do not change; stored sources that mention the old name are rewritten. A renamed definition's spec properties move with it; one with locked properties or a locked assumption is refused (`spec.locked`): a human must unlock it first, or define the new name alongside it. Laws are not renamed here; they move with `rename_namespace`. Result: {}.", one_at_a_time!()),
        input_schema = schema::<tools::RenameParams>()
    )]
    async fn rename(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("rename", args).await
    }

    #[tool(
        description = concat!("Move a whole namespace: every name in namespace OLD (at any depth) becomes `NEW.…`, data types with their constructors, specs and laws included. Hashes do not change; stored sources that mention them are rewritten. A locked law in it, or a definition with locked properties or a locked assumption, refuses the whole move with `spec.locked`. Result: {\"moved\": [{\"kind\", \"old\", \"new\"}]}.", one_at_a_time!()),
        input_schema = schema::<tools::RenameNamespaceParams>()
    )]
    async fn rename_namespace(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("rename_namespace", args).await
    }

    #[tool(
        description = concat!("Check specs and laws: run each property on inputs generated from its types, shrink any failure to a small counterexample, and cache the result by content hash (unchanged code is not re-run). With `name`, check that definition's spec, one property (`name/prop`) or a law (library ones too); a handler's or an effect's name also checks its conformance rows (`HANDLER/LAW`); without, check everything outside installed libraries. A data type T with both `(generate-via f)` and `(canonical-via g)` has a synthesized law `T/round-trip`, (eq (f (g v)) v) over generated v, selected with `check T` or `check T/round-trip` and included in a check without `name`. A property input of an `(opaque)` type without generate-via is refused at define time with `check.ungeneratable`. `define` and `update` already run the checks they make stale. Statuses: passed, failed, budget_exceeded, unimplemented, type_mismatch, effectful (the implementation brings IO, or state reaching a generated input, into the property, so it is not run; see todo), unchecked. `unchecked` means out of time (about 2 s within define/update, 30 s here) or blocked by a todo entry. `check` runs only what is not cached (with `exhaustive: true`, also cached passes short of an example or a complete enumeration; never a cached failure); pass `seed` (an integer, or \"random\") to re-run; results give `seed` as a string, which can be passed back to reproduce them. `trials` is clamped to 1..=100000. With `exhaustive: true`, each property instead runs on every input of size 0, then 1, 2, … until its share of the time runs out, a failure (then one of the smallest counterexamples, not shrunk, seed 0), or the inputs run out (`complete` only for finite domains: Unit, Bool and data built from them; Float and Char inputs run out too, but only their edge cases are enumerated); remembered counterexamples still run first (a failure found that way is reported as in a sampled check), and if not even size 0 finishes it falls back to random trials. With `exhaustive`, a `check.exhaustive_stopped` warning means enumerating the next size would pass the enumerator's limit on value nodes, so it stopped before its time ran out (the warning is not cached: a result read from the cache does not show it). `trials` counts the inputs tried, generated or enumerated. `evidence` is example, sampled, exhaustive or proved; `bound` is the largest size finished (for an exhaustive failure, the counterexample's size). A pass never replaces a stronger cached pass, and the stronger one is reported (a concurrent check's stronger pass stays cached, though this reply shows its own run). `exhaustive` does not apply to adequacy. With `prove: true`, each property is also given to an SMT solver (z3; `ALANG_SMT`) within the same time budget: pure, total, first-order Int/Bool/Char/data code (function arguments that are named functions, builtins or lambdas at the call site are specialised), with structural induction; each result then has `proof`: {\"status\": proved, refuted, unknown, timeout, not_attempted, no_solver or vacuous, \"method\"?, \"callees\"?, \"by\"?, \"solver\"?, \"assumptions\"? (the assume-total names it rests on), \"reason\"?}. A proof may use callees' proved props as axioms instead of their bodies (`method: modular`, `callees` the definitions it went through, `by` only for an induction, e.g. `induction on xs`); it stays valid while the callees' props it used stay proved (proving more keeps it; changing one needs `prove` again); a callee's new implementation keeps it once those props are proved again. `not_attempted`: `reason` names the first thing outside the fragment (e.g. `uses String in f`, `uses a function value in f`, `possible division by zero at PATH`, `possible invalid int->char at PATH`, `a call may break g/row at PATH` (a function is proved assuming its own requires rows, so every call of it must meet them); prove attempts a property whose input is an opaque type T with `(generate-via f)` over f's input instead (for every r, `P (f r)`), when f is in the fragment; an opaque type nested inside another input's type is still not attempted, `uses opaque type lib.std.map.Map<Int,Int>`, nor is a property that uses eq, compare, hash or show at a type holding a canonical-via type, `uses eq on lib.std.map.Map<Int,Int>, which has canonical-via, in f`); `unknown`: the solver could not decide (e.g. a law that needs a lemma); `timeout`: the proof ran out of time (reason `cancelled` when the call was halted). `vacuous`: its requires rows can never hold together, so it proves nothing (never cached); a proved proof's `reason` is a note when that check was undecided (such a proof is not cached, so the next `prove` checks again). A `check.smt_mismatch` warning means the solver and the interpreter disagreed: an alang bug, not yours; the sampled evidence stands and nothing is cached. A proved pass has evidence proved and its proof is cached (later checks and views show it without `prove`); a property that can't be proved keeps its sampled evidence; a refutation is a failure with the solver's counterexample; `prove` does not apply to adequacy. A proof trusts the solver's unsat (not certified): ALANG_SMT decides which solver that is. With `prove`, the calls in the implementation of each spec being checked to a callee whose spec has `(requires …)` rows are also checked: a call that may break one gets a `spec.precondition` warning on the caller's result, with the arguments (replayed in the interpreter, cached; never an error). A requires row (`name/row`) is not a property: `check` on it is `check.not_a_property`. Result: {\"checks\": [{\"property\", \"status\", \"counterexample\", \"fault\", \"seed\", \"trials\", \"discarded\", \"warnings\", \"drifted\", \"evidence\", \"bound\", \"complete\", \"proof\"?}], \"summary\": {\"passed\", \"failed\", \"unchecked\", \"unimplemented\", \"drifted\"}, \"stale\"?, \"cancelled\"?, \"notes\"?}. `stale: true`: the codebase changed while it ran, so re-run `check` for the current names. A cancelled check reports and caches what it finished, with `cancelled: {\"code\": \"check.cancelled\", \"message\"}` when it cut any property or proof attempt (or, in adequacy, mutant) short; a proof it cut short is not cached. `notes` holds an `internal` note when a counterexample contradicted a concurrent pass (the failure is kept), a `check.no_solver` note when `prove` found no solver, and a `check.preconditions_unchecked` note naming the callers (and why) whose calls to callees with requires rows `prove` could not check (these two have `severity`: \"info\"). With adequacy: true and a name, mutates the implementation (or, for a law, the definition named by target) in a rolled-back scratch copy and reports {\"adequacy\": {\"score\": {\"killed\", \"run\"}, \"survived\": [{\"operator\", \"path\", \"mutant_source\", \"diff\"}], \"unrun\", \"dropped\", \"unapplied\"?, \"stuck_in_todo\"?: {\"code\": \"adequacy.stuck_in_todo\", \"count\", \"hint\"}, \"capped\", \"name\", \"subject\", \"warning\"?: {\"code\": \"adequacy.no_mutants_ran\", \"message\"}}}: unrun = out of time (about 10 s); of the dropped mutants, `unapplied` (when any) did not apply (did not type-check, or its re-affirm was refused), which is normal, and `stuck_in_todo` (when any) left a definition the properties reach in todo, so they were never checked; `warning` is set when no mutant ran, so the score means nothing, and its message gives the counts; a spec that does not already pass is refused with `check.needs_work`, and library code with `lib.read_only`; each survivor is a change your properties fail to catch. Past 2 × the eval slots + 8 runs waiting for a slot (ALANG_EVAL_THREADS, default min(4, cores)), a new eval, check or debug call is refused with `mcp.busy`: retry once some have replied.", off_the_queue!()),
        input_schema = schema::<tools::CheckParams>()
    )]
    async fn check(
        &self,
        args: JsonObject,
        cx: RequestContext<RoleServer>,
    ) -> Result<CallToolResult, McpError> {
        self.run_cancellable("check", args, cx).await
    }

    #[tool(
        description = concat!("List the definitions an `update` left broken (no longer type-checking, or with a changed type other than its effect rows), with the reason. It also lists `spec.unimplemented`, `spec.type_mismatch`, `spec.effectful_property` and `spec.failed` entries (a spec without an implementation, a definition that does not fit its spec, a property that would do IO, itself or through the definition it specifies, a failing property), which a `define` can create too. Fix `spec.unimplemented` with `define`, and the rest with `update`. `effect.assumption_stale`: an (assume-total NAME) claim was made for an older NAME; re-affirm it with define (or update) once you have checked that NAME still terminates, or remove it with `unassume`. `effect.law_effects`: an effect's law (`EFFECT/LAW`) now does more than the effect's operations (a helper it calls changed); `update` the effect or the helper. `conforms.*` (or a type error) on a conformance row `HANDLER/LAW`: the handler no longer handles the effect as the law needs; `update` the handler. A pending row was never bound: its reason says how it gets one. `spec.locked_drift`: a locked property's helper moved; revert the helper, or leave it for a human to re-approve (`alang lock`). `update` can't fix it. `type.hole`: the definition has typed holes; `fill` them. `type.hole_dependency`: it reaches a definition with holes. Result: {\"items\": [{\"kind\", \"name\", \"reason\", \"holes\"?: [{\"label\", \"number\", \"name\", \"paths\", \"spans\": [{\"start\", \"end\", \"line\", \"column\"}], \"expected\", \"effects\", \"locals\": [{\"name\", \"type\"}], \"candidates\"}]}]}.", one_at_a_time!()),
        input_schema = schema::<tools::TodoParams>()
    )]
    async fn todo(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("todo", args).await
    }

    #[tool(
        description = concat!("List every (assume-total NAME) claim: a human-auditable statement that NAME terminates, which removes `div` from its row (and so from its callers'). `stale`: NAME changed since, so the claim no longer applies (re-affirm with define or update). `lock`: a human approved it (locked), and it has since been re-affirmed (drifted); a locked claim can't be removed. Result: {\"assumptions\": [{\"name\", \"stale\", \"lock\": \"locked\"|\"drifted\"|null}]}.", one_at_a_time!()),
        input_schema = schema::<tools::AssumptionsParams>()
    )]
    async fn assumptions(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("assumptions", args).await
    }

    #[tool(
        description = concat!("Remove NAME's (assume-total NAME) claim, so any `div` it removed comes back, and re-check NAME's dependents: those that still check move, the rest go to todo. Refused with `spec.locked` when a human locked the claim, with `lib.read_only` under a library mount, and with `store.not_found` when there is none. Result: {\"moved\": [{\"kind\", \"name\", \"old\", \"new\"}], \"todo\": [{\"kind\", \"name\", \"reason\"}]}.", one_at_a_time!()),
        input_schema = schema::<tools::UnassumeParams>()
    )]
    async fn unassume(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("unassume", args).await
    }

    #[tool(
        description = concat!("Start a debug session: run `expr` in the interpreter (as `eval` does), or with `replay: {property, implementation?}` re-run a property's most recent failing check with its counterexample (`debug.no_failure` if it has none), paused where the first source expression begins (for a replay: inside the property, its inputs bound). Then use `debug_step`, `debug_frames`, `debug_eval`, `debug_watch`, `debug_snapshot`/`debug_rewind`/`debug_fork`, `debug_redefine` and `debug_end` with the session id; breakpoints (`debug_break`) are server-wide. Limits: `max_steps` (default and maximum 1000000000) and `timeout_ms` (default 5000, at most 60000; time spent paused does not count); `seed` picks the interleaving as `eval`'s does, and the clock is always virtual; a session idle for 10 minutes ends; at most 4 are open, and starting a fifth ends the least recently used. Any change to the codebase (define, update, rename, unassume, libraries…), or an `internal` error the server recovered from, makes open sessions stale: their next call fails with `debug.stale`. Result: {\"session\", \"limits\": {\"max_steps\", \"timeout_ms\"}, ...a stop as `debug_step` reports it, \"notes\" included: code reaching `todo` runs as stored, with an `eval.stale` note per name}. File access and the network follow eval's rules.", off_the_queue!()),
        input_schema = schema::<tools::DebugStartParams>()
    )]
    async fn debug_start(
        &self,
        args: JsonObject,
        cx: RequestContext<RoleServer>,
    ) -> Result<CallToolResult, McpError> {
        self.run_cancellable("debug_start", args, cx).await
    }

    #[tool(
        description = concat!("Run a debug session on: `step` to the next source expression (a call, let, if, match or function body) in any task; `next` to the next one not inside a call the current expression makes; `finish` until the current frame returns; `continue` until a breakpoint, a watched write, a fault or the end. Result, one of: {\"location\": LOC} (paused); {\"returned\": VALUE or null, \"location\": LOC} (after finish); {\"value\"} or {\"exit_code\"} (the program ended, with \"ended\": true); {\"fault\": {\"code\", \"message\"}, \"location\": LOC or null, \"backtrace\": [\"in f: …\"], \"final\"} (paused before the fault unwinds; when `final`, the run ends with it: stepping fails with `debug.ended`, while frames and eval still work unless the reply also says \"ended\": true). Both end reports add \"snapshots\": [name] when the session holds any. A breakpoint's stop adds {\"breakpoint\": {\"id\", \"errors\"?}}; a watch's stop is {\"watch\": {\"id\", \"target\", \"index\"?, \"old\"?, \"new\", \"compared\"?, \"why\"?}, \"location\": LOC} (see `debug_watch`). Each also has \"stdout\"/\"stderr\" when the program wrote any since the last stop, and the report that ends the run has \"notes\" when there are any (e.g. `net.not_allowed`: debug sessions are loopback-only unless `--allow-net`). Cancelling a step pauses the session at the next stop (the reply is dropped: see where with `debug_frames`; in-process replies carry \"interrupted\": true). While the previous command on the session runs, calls on it get `debug.busy`; `debug_end` interrupts and ends a busy session. ", "LOC = {\"at\": \"in f: (* n 2)\", \"task\", \"name\", \"path\"?, \"text\"?, \"spawned_in\"?}.", off_the_queue!()),
        input_schema = schema::<tools::DebugStepParams>()
    )]
    async fn debug_step(
        &self,
        args: JsonObject,
        cx: RequestContext<RoleServer>,
    ) -> Result<CallToolResult, McpError> {
        self.run_cancellable("debug_step", args, cx).await
    }

    #[tool(
        description = concat!("Set a breakpoint at a node path of a definition, as locations and errors print paths (`f/body/fn-body/then/arg[1]`; a bare name stops on every entry). Server-wide: set before or during sessions; every session stops there, in every step mode, from its next step. `when`: a pure Bool expression over the frame's locals, typed there (`typing: per_hit` when it needs the paused instance's types); the run stops only when it is true, and a condition that fails to type or faults stops with `breakpoint.errors`. A path that never runs is `debug.no_path` (its hint lists nearby paths). A path below a definition reached through an alias is spelt with the definition's preferred name (the `debug.no_path` hint lists that spelling). Breakpoints stick to the definition: a rename follows it; an `update` moves it when the path still exists, else it is `orphaned` (never hits), and it revives if a later update brings the path back. A session that redefined the definition (`debug_redefine`) resolves the path again in its new code, and stops there, or nowhere when the path is gone. Result: {\"id\", \"path\", \"when\"?, \"typing\"?: \"once\"|\"per_hit\"}.", one_at_a_time!()),
        input_schema = schema::<tools::DebugBreakParams>()
    )]
    async fn debug_break(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("debug_break", args).await
    }

    #[tool(
        description = concat!("Remove a breakpoint by its id (`debug.no_breakpoint` if there is none). Result: {\"removed\": true}.", one_at_a_time!()),
        input_schema = schema::<tools::DebugUnbreakParams>()
    )]
    async fn debug_unbreak(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("debug_unbreak", args).await
    }

    #[tool(
        description = concat!("List the server's breakpoints; with `session`, that session's watches too, its redirects (`debug_redefine`), and how its redefinitions retarget each breakpoint (\"session\": moved to the new code, or orphaned there). Result: {\"breakpoints\": [{\"id\", \"path\", \"when\"?, \"typing\"?, \"orphaned\"?: why it no longer applies, \"session\"?: {\"moved_to\": \"#hash\", \"typing\"?: as typed in the new code} | {\"orphaned\": why}}], \"redirects\"?: [{\"name\", \"from\", \"to\"}] (when it has any), \"watches\"?: [{\"id\", \"target\", \"index\"?, \"value\"}]} (\"redirects\" and \"session\" also while the session is busy, not once the session has ended or gone stale); when the watches can't be listed (e.g. `debug.busy` while the previous command on the session runs, or `debug.ended`), \"watches_error\": {\"code\", \"message\"} in place of \"watches\".", one_at_a_time!()),
        input_schema = schema::<tools::DebugBreaksParams>()
    )]
    async fn debug_breaks(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("debug_breaks", args).await
    }

    #[tool(
        description = concat!("Show a paused session's tasks and their frames, innermost first, each with its location and its locals by source name, printed as alang values (at most 200 characters; `<moved>`: the frame no longer holds it). At most 64 frames per task: `elided` counts those left out between the innermost and outermost. Result: {\"tasks\": [{\"task\", \"current\", \"spawned_in\"?, \"elided\"?, \"frames\": [{\"frame\", \"location\", \"locals\": [{\"name\", \"value\"}]}]}]}. `debug.busy` while the previous command on the session runs.", one_at_a_time!()),
        input_schema = schema::<tools::DebugSessionParams>()
    )]
    async fn debug_frames(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("debug_frames", args).await
    }

    #[tool(
        description = concat!("Evaluate an expression in a paused session's frame (`frame` 0 is the innermost of `task`, by default the paused task), with that frame's locals and the current definitions in scope, in the paused program's memory, with the session's step and time limits afresh (so it works after the run ran out of either); the session is left as it was. It must be pure: io, async and declared effects it doesn't handle itself (the paused program's handlers are out of reach) are refused (`debug.eval_effect`), and so is writing to a Ref or Array that existed before it. A local the frame no longer holds is `debug.unavailable`. Result: {\"value\", \"type\", \"effects\": [label], \"instance\"?: {var: type}, \"notes\"?, \"ended\"?} (`ended`: true when the session was ended while it ran; later calls get `debug.ended`). The expression is typed at the paused instance: in a polymorphic definition, each of the definition's type variables a local's value shows is its concrete type (`x : a` holding 3 is an Int, and `instance` says `{\"a\": \"Int\"}`); one no value shows (an empty list, a function) stays a variable, and using it at a concrete type is a `type.mismatch` whose hint names the local. `debug.busy` while the previous command on the session runs.", off_the_queue!()),
        input_schema = schema::<tools::DebugEvalParams>()
    )]
    async fn debug_eval(
        &self,
        args: JsonObject,
        cx: RequestContext<RoleServer>,
    ) -> Result<CallToolResult, McpError> {
        self.run_cancellable("debug_eval", args, cx).await
    }

    #[tool(
        description = concat!("Watch a Ref or Array in a paused session: `expr` is typed and evaluated in the frame (`frame`, default 0, of `task`) as `debug_eval` does, and must give a Ref or Array the program already holds (`debug.watch_type` otherwise: locals can't be rebound, so watch the Ref or Array a local holds; one the expression makes is `debug.watch_fresh`); `index` watches one Array element (`debug.watch_index` past its end). The session then pauses just after any write that changes it (by `eq`), in every step mode: {\"watch\": {\"id\", \"target\", \"index\"?, \"old\"? (none for a push), \"new\"}, \"location\": the writing frame}; values `eq` can't compare (functions, or too large) pause on every write, with \"compared\": false and \"why\". Watches last until `debug_unwatch` or the session's end; `debug_breaks {session}` lists them. Cancelling it sets no watch. Result: {\"id\", \"target\", \"index\"?, \"value\", \"ended\"?} (`ended`: true when the session was ended while it ran; later calls get `debug.ended`). `debug.busy` while the previous command on the session runs.", off_the_queue!()),
        input_schema = schema::<tools::DebugWatchParams>()
    )]
    async fn debug_watch(
        &self,
        args: JsonObject,
        cx: RequestContext<RoleServer>,
    ) -> Result<CallToolResult, McpError> {
        self.run_cancellable("debug_watch", args, cx).await
    }

    #[tool(
        description = concat!("Remove a session's watch by its id. Result: {\"removed\": true}; `debug.no_watch` if it has none by that id. `debug.busy` while the previous command on the session runs.", one_at_a_time!()),
        input_schema = schema::<tools::DebugUnwatchParams>()
    )]
    async fn debug_unwatch(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("debug_unwatch", args).await
    }

    #[tool(
        description = concat!("Snapshot a paused session's whole state (heap, every task, breakpoint and watch state, output so far) under `name` (default s1, s2…). Not at a fault stop (`debug.snapshot_here`). Per session at most 32 snapshots and about 256 MB in all (`debug.snapshot_cap`: drop one with `debug_drop`). Snapshots live in server memory and keep a session open after its program ends, for `debug_rewind`. They are lost with the session: when it idles out (10 minutes), goes stale, is evicted (the least recently used of 4) or is ended. Result: {\"snapshot\", \"steps\", \"tasks\"}. `debug.busy` while the previous command on the session runs. A cancelled `debug_snapshot` keeps nothing.", off_the_queue!()),
        input_schema = schema::<tools::DebugSnapshotParams>()
    )]
    async fn debug_snapshot(
        &self,
        args: JsonObject,
        cx: RequestContext<RoleServer>,
    ) -> Result<CallToolResult, McpError> {
        self.run_cancellable("debug_snapshot", args, cx).await
    }

    #[tool(
        description = concat!("List a session's snapshots. Result: {\"snapshots\": [{\"name\", \"steps\", \"tasks\", \"io_since\"}], \"diverged\"} (`io_since`: io operations run since the snapshot; `diverged`: a rewind went back past io).", one_at_a_time!()),
        input_schema = schema::<tools::DebugSessionParams>()
    )]
    async fn debug_snapshots(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("debug_snapshots", args).await
    }

    #[tool(
        description = "Restore a snapshot of this session; it is kept, so you can rewind to it again. Works after the program ended. Io can't be undone: when any ran since the snapshot (console, files, network) the reply has \"diverged\": true and \"io\" lists it ([{\"kind\": \"console\"|\"file\"|\"network\", \"op\", \"target\"?, \"write\", \"count\"?}]: file and network operations with their path or address), and io runs again when the program re-executes it. A socket closed since the snapshot faults on use (`debug.socket_gone`); one still open is the same live connection: what was read from it since the snapshot is not read again. The io list keeps at most 1000 entries (the oldest; consecutive repeats merge with a count); later operations are only counted, in \"io_dropped\", so the list can be incomplete. Once any rewind has diverged, `debug_snapshots` says \"diverged\": true for the session from then on. The io list is the session's whole history across rewinds, so io run on a branch a rewind abandoned is listed too. Result: the snapshot's stop as `debug_step` reports it, plus \"rewound\", \"diverged\"?, \"io\"?, \"io_dropped\"?. `debug.no_snapshot` for a name the session doesn't have; `debug.busy` while the previous command on the session runs; it runs off the queue, so other calls proceed meanwhile; pipelined requests may run in any order, so wait for each reply before sending the next. A cancelled `debug_rewind` still rewinds (it doesn't run the program).",
        input_schema = schema::<tools::DebugSnapshotRefParams>()
    )]
    async fn debug_rewind(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("debug_rewind", args).await
    }

    #[tool(
        description = concat!("Drop a snapshot of a session. A session whose program has ended ends with its last snapshot. Result: {\"dropped\": bool}.", one_at_a_time!()),
        input_schema = schema::<tools::DebugSnapshotRefParams>()
    )]
    async fn debug_drop(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("debug_drop", args).await
    }

    #[tool(
        description = concat!("Start a new, independent session from a snapshot of `session`, paused where the snapshot was; the parent may be paused, running or ended. `set: {local: expr}` first overrides locals of the paused frame: each expression is typed there (as `debug_eval`) and must have exactly the local's type (`debug.set_type`; `debug.set_local` for a name that isn't a local the frame still uses). The overrides are simultaneous: each sees the snapshot's locals, so `{\"x\": \"1\", \"y\": \"x\"}` sets y to the old x; a refused or failing one leaves no fork. The fork has no sockets (using one faults with `debug.socket_in_fork`), its own snapshots (none at first), the snapshot's watches and the server's breakpoints; it counts toward the 4 open sessions. When the parent did io since the snapshot, the fork is diverged from the world: \"diverged\": true and \"io\" (+ \"io_dropped\") as `debug_rewind` lists it. Result: {\"session\", \"forked_from\": {\"session\", \"snapshot\"}, \"set\"?: {local: value}, \"diverged\"?, \"io\"?, \"io_dropped\"?, ...the stop as `debug_step` reports it}. `debug.no_snapshot` for a name the parent doesn't have. A cancelled `debug_fork` ends its fork.", off_the_queue!()),
        input_schema = schema::<tools::DebugForkParams>()
    )]
    async fn debug_fork(
        &self,
        args: JsonObject,
        cx: RequestContext<RoleServer>,
    ) -> Result<CallToolResult, McpError> {
        self.run_cancellable("debug_fork", args, cx).await
    }

    #[tool(
        description = "Redefine a `def` term in this session only, without changing the codebase: `source` is a def form naming it (full name or relative to its namespace, as `update` takes), checked at the old type exactly (`debug.redefine_type`, naming both types; a holed or more general body is fine, and a hole faults `eval.hole` when run). Only def terms (`debug.redefine_kind` for data types, effects, specs and laws). New calls of the old definition run the new code, frames already running finish in the old code, and a CAF already computed keeps its value where it is held; new uses compute the new definition. Redefining again replaces the code; redefining back to the code the session started with removes the redirect. Rewinds keep the redirects and forks inherit them; other sessions are untouched. At a pause it applies at once (\"live\": true, with the paused \"location\"); at a fault stop, a final fault or after the program ended (a session kept by its snapshots) it is only recorded (\"live\": false) and applies from the next rewind, and to forks. Breakpoints on the definition follow it in this session when their path (and `when`) still works in the new code, else they are orphaned here; other sessions are untouched (`debug_breaks {session}` shows this session's view). Paths resolve in the stored code, so a path only the new code has can't be set with `debug_break` (`debug.no_path`). With `commit: true` it then runs `update` with `source` (\"commit\": as `update` replies): this session stays usable (its redirects, snapshots and breakpoints carry on), and every other session goes stale; a refused update (\"commit_refused\": its errors) changes nothing, and the redefinition stays this session's only. The commit applies even if the session was ended meanwhile. After a commit, a breakpoint on a definition that depends on the committed one may show \"moved_to\" with that dependent's old hash in `debug_breaks {session}`: the session still runs the old dependent. Result: {\"name\", \"hash\" (the new code's, `#` + short hash, `#HASH:N` for member N > 0 of a recursive group, as are \"from\" and \"to\"; the code the session started with when \"removed\"), \"names\" (every name sharing the old hash, e.g. a user alias of a std definition), \"type\", \"redirects\": [{\"name\", \"from\", \"to\"}] (all of this session's), \"breakpoints\"?: {\"moved\": [id], \"orphaned\": [{\"id\", \"why\"}]} (this definition's, when either is non-empty), \"removed\"?: true, \"live\", \"location\"?, \"ended\"?, \"commit\"?, \"commit_refused\"?: [error]} (`ended`: the program has ended, so only a rewind runs it again, or the session was ended meanwhile; never with \"live\": true). `debug.busy` while the previous command on the session runs; it runs off the queue, so other calls proceed meanwhile; pipelined requests may run in any order, so wait for each reply before sending the next. Not cancellable: it doesn't run the program, so a cancelled `debug_redefine` still applies.",
        input_schema = schema::<tools::DebugRedefineParams>()
    )]
    async fn debug_redefine(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("debug_redefine", args).await
    }

    #[tool(
        description = concat!("End a debug session; later calls on it fail with `debug.ended`. A session whose command is still running is interrupted and ended. Result: {\"ended\": true}.", one_at_a_time!()),
        input_schema = schema::<tools::DebugSessionParams>()
    )]
    async fn debug_end(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("debug_end", args).await
    }

    #[tool(
        description = concat!("Read the notes on a current name, oldest first. `name` may be a unique short name, such as `http.http-serve` for `lib.std.http.http-serve`; the reply's `name` is the full one (several matches: `store.ambiguous`, naming them). A note is stale when the name has moved to a new version since the note was written or last edited, either because it was updated or because something it depends on was (dependents move with their dependencies); re-check it, then `note_edit` it. Result: {\"name\", \"notes\": [{\"id\", \"created\", \"at\", \"stale\", \"text\"}]}.", one_at_a_time!()),
        input_schema = schema::<tools::NotesParams>()
    )]
    async fn notes(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("notes", args).await
    }

    #[tool(
        description = concat!("Attach a note to a current definition or type (specs and laws take none): rationale, invariants, gotchas, notes to future agents. Notes are hidden: other readers see only a count until they call `notes`, so writing one costs them nothing. Notes follow renames and do not change hashes. Result: {\"id\"}.", one_at_a_time!()),
        input_schema = schema::<tools::NoteAddParams>()
    )]
    async fn note_add(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("note_add", args).await
    }

    #[tool(
        description = concat!("Replace a note's text. This also marks it as checked against the name's current version, so it is no longer stale. Result: {}.", one_at_a_time!()),
        input_schema = schema::<tools::NoteEditParams>()
    )]
    async fn note_edit(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("note_edit", args).await
    }

    #[tool(
        description = concat!("Delete a note. Its id is not reused. Result: {}.", one_at_a_time!()),
        input_schema = schema::<tools::NoteDeleteParams>()
    )]
    async fn note_delete(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("note_delete", args).await
    }

    #[tool(
        description = concat!("Compile a definition of type (-> Unit Unit) and everything it uses into a native executable; it may not leave a declared effect unhandled (`type.unhandled_effect`), except std's `Fs`, which the build handles with `with-real-fs`. Top-level splices are expanded first; a `quote` reachable at runtime is a `build.*` error. The output may not be a directory, the codebase file or its siblings, the interaction log, an export directory, or, unless `--allow-fs`, a path outside the codebase's directory (`build.bad_output`). `build.stale` if `main` reaches a name in `todo`. Result: {\"binary\": absolute path}.", one_at_a_time!()),
        input_schema = schema::<tools::BuildParams>()
    )]
    async fn build(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("build", args).await
    }

    #[tool(
        description = concat!("Install a library bundle (a directory written by `alang lib pack`, relative to the codebase file's directory, or `builtin` for the std library built into this server) read-only at `lib.NAME` (or `as`), its dependencies nested at `MOUNT.lib.DEP`; the bundle's state hash is verified (`lib.state_mismatch`). Mounted names can be used but not changed (`lib.read_only`). Installing again after a forced `lib_remove` re-checks the users it put in todo (`lib.removed: …`): `cleared` lists those that check again, `todo` those that still fail (reason `lib.installed: …`); users of a name the bundle doesn't bring back keep their `lib.removed: …` entry. Result: {\"installed\": [{\"mount\", \"name\", \"version\", \"state\", \"source\"}], \"cleared\": [{\"kind\", \"name\"}], \"todo\": [{\"kind\", \"name\", \"reason\"}]}.", one_at_a_time!()),
        input_schema = schema::<tools::LibInstallParams>()
    )]
    async fn lib_install(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("lib_install", args).await
    }

    #[tool(
        description = concat!("Move an installed library to a new bundle (a directory, or `builtin` for the std library built into this server) of the same library (its lib.toml `name`; another is refused with `lib.different_library`). Users of changed names are re-checked: those still checking move, the rest go to todo with reason `lib.upgraded: …`; users of removed names get `lib.removed: …`, which a later upgrade that brings the name back clears (re-checking them as for a changed name); `cleared` lists them. `dry_run` changes nothing. Result: {\"changed\": [{\"kind\", \"name\", \"old_type\", \"new_type\"}], \"added\": [{\"kind\", \"name\"}], \"removed\": [{\"kind\", \"name\"}], \"moved\": [{\"kind\", \"name\", \"old\", \"new\"}], \"todo\": [{\"kind\", \"name\", \"reason\"}], \"cleared\": [{\"kind\", \"name\"}]}.", one_at_a_time!()),
        input_schema = schema::<tools::LibUpgradeParams>()
    )]
    async fn lib_upgrade(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("lib_upgrade", args).await
    }

    #[tool(
        description = concat!("Remove an installed library. Refused with `lib.in_use` while code uses it, unless `force` (that code goes to todo with reason `lib.removed: …`). Result: {\"removed\": number of names removed, \"todo\": [{\"kind\", \"name\", \"reason\"}]}.", one_at_a_time!()),
        input_schema = schema::<tools::LibRemoveParams>()
    )]
    async fn lib_remove(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("lib_remove", args).await
    }

    #[tool(
        description = concat!("List installed libraries, nested dependencies included. Result: {\"libs\": [{\"mount\", \"name\", \"version\", \"state\", \"source\"}]}.", one_at_a_time!()),
        input_schema = schema::<tools::TodoParams>()
    )]
    async fn libs(&self, args: JsonObject) -> Result<CallToolResult, McpError> {
        self.run("libs", args).await
    }
}

#[tool_handler(router = self.tool_router)]
impl ServerHandler for AlangServer {
    /// Known tools go through the router; an unknown name goes to `route` too, so that it is
    /// answered with `mcp.unknown_tool` in the usual body, and logged.
    async fn call_tool(
        &self,
        request: CallToolRequestParams,
        context: RequestContext<RoleServer>,
    ) -> Result<CallToolResponse, McpError> {
        // The request's own `_meta` clientInfo first (a 2026-07-28 client may never send
        // `initialize`), then the initialize handshake's (DX1 §5).
        if let Some(info) = context.client_info() {
            let _ = self
                .client
                .get_or_init(|| json!({"name": info.name, "version": info.version}));
        }
        if self.tool_router.has_route(&request.name) {
            let tcc = ToolCallContext::new(self, request, context);
            return self.tool_router.call(tcc).await;
        }
        let args = request.arguments.unwrap_or_default();
        Ok(self.run(&request.name, args).await?.into())
    }

    fn get_info(&self) -> ServerConfig {
        ServerConfig::new(ServerCapabilities::builder().enable_tools().build())
            .with_server_info(Implementation::new("alang", env!("CARGO_PKG_VERSION")))
            .with_instructions(INSTRUCTIONS)
    }
}

/// Serves MCP over stdio until the client disconnects.
pub async fn serve(path: PathBuf) -> Result<(), Box<dyn std::error::Error>> {
    let worker = Worker::open(path).map_err(|d| d.message)?;
    serve_worker(worker).await
}

/// Serves MCP over stdio with an already opened worker, so that the caller can report an
/// image that won't open (e.g. `store.needs_rewrite`) with its code and hint.
pub async fn serve_worker(worker: Worker) -> Result<(), Box<dyn std::error::Error>> {
    let service = AlangServer::new(worker)
        .serve(rmcp::transport::stdio())
        .await?;
    service.waiting().await?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Task 0's measurement (Execution notes).
    const INSTRUCTIONS_LINES_BEFORE_S1: usize = 65;

    /// The user's cap on INSTRUCTIONS' total length (2026-12-02).
    const INSTRUCTIONS_MAX_CHARS: usize = 21_000;

    #[test]
    fn the_router_lists_every_tool() {
        let dir = tempfile::Builder::new()
            .prefix("alang-mcp-server-")
            .tempdir()
            .unwrap();
        let s = AlangServer::new(Worker::open(dir.path().join("code.db")).unwrap());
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
    }

    /// A reader error's position fields, with their bases (F2 Task 17).
    #[test]
    fn instructions_give_a_reader_errors_position_fields() {
        for want in [
            "\"line\" and \"column\" (from 1, column in chars)",
            "\"offset\" (bytes from 0)",
        ] {
            assert!(INSTRUCTIONS.contains(want), "INSTRUCTIONS lack {want}");
        }
    }

    #[test]
    fn instructions_mention_the_y1_sugar() {
        for want in [
            "#f\"n = {(show n)}\"",
            "{{ }} are braces",
            "calls string-append",
            "(do (println \"a\") 1)",
            "(cond ((< x 0) -1) (else 1))",
            "(->> xs (filter even?) (map inc)) = (map inc (filter even? xs))",
            "error paths name the expansion",
            "else required",
        ] {
            assert!(INSTRUCTIONS.contains(want), "{want} missing");
        }
    }

    #[test]
    fn instructions_mention_n5b() {
        for want in [
            "bytes fmt regex hashmap hashtrie task net http",
            "regex-find",
            "hm-put",
        ] {
            assert!(INSTRUCTIONS.contains(want), "{want} missing");
        }
        assert!(INSTRUCTIONS.lines().count() <= 65);
    }

    #[test]
    fn the_instructions_fit() {
        // 64 lines with V6's requires and modular text folded in (replacing text, adding no
        // line), plus the one Net line networking (N4) adds.
        assert!(INSTRUCTIONS.lines().count() <= 65);
        // A total cap too (user, 2026-12-02): lines grew long instead of many. Phases replace
        // text to stay under it, as they do for lines.
        let chars = INSTRUCTIONS.chars().count();
        assert!(
            chars <= INSTRUCTIONS_MAX_CHARS,
            "INSTRUCTIONS is {chars} characters, over the {INSTRUCTIONS_MAX_CHARS} cap"
        );
        // L1 replaces S1's interim clause inside the same line, adding none.
        for want in [
            "(opaque)",
            "generate-via",
            "canonical-via",
            "resolve.opaque_ctor",
        ] {
            assert!(INSTRUCTIONS.contains(want), "{want} missing");
        }
        assert!(!INSTRUCTIONS.contains("arbitrary, invalid tree"));
    }

    /// A1 T9 (H-4): results print short hashes, which tools take back as names.
    #[test]
    fn instructions_mention_hash_prefixes() {
        assert!(INSTRUCTIONS.contains(
            "history take a hash prefix as results show it: 8+ hex, 64 with `full_hashes: true`."
        ));
        assert_eq!(INSTRUCTIONS.lines().count(), 65);
    }

    #[test]
    fn instructions_mention_n5a() {
        for want in [
            "json random queue heap float bytes",
            "json-parse",
            "random-from-seed",
            "take a std.random Gen",
            "Floats include #nan",
            "is-finite x",
        ] {
            assert!(INSTRUCTIONS.contains(want), "{want} missing");
        }
        assert!(!INSTRUCTIONS.contains("pass it on"));
        assert!(INSTRUCTIONS.lines().count() <= 65);
    }

    #[test]
    fn instructions_state_the_argument_order_rule() {
        assert!(INSTRUCTIONS.contains(
            "an operation on a value takes that value last; functions and configuration come \
             first; math and comparison operators and symmetric combiners keep their natural order"
        ));
        // S1 replaces text, adding no lines (spec §4): the count Task 0 recorded.
        assert_eq!(INSTRUCTIONS.lines().count(), INSTRUCTIONS_LINES_BEFORE_S1);
        for stale in [
            "(with-mutex m ",
            "spawn : (-> Scope",
            "tcp-read c n",
            "tcp-write c bytes",
            "reader-line-max r max",
            "reader-until-max r delim",
            "reader-until r delim",
            "reader-exact r n",
            "write-string c s",
            "serve l handler",
            "get client url-string",
            "request client",
            "shift-left (wraps like *)",
            "bytes-slice (start, end exclusive)",
        ] {
            assert!(!INSTRUCTIONS.contains(stale), "{stale}");
        }
        for want in [
            "tcp-read n c",
            "tcp-write bytes c",
            "reader-line-max max r",
            "serve handler l",
            "send v ch",
            "(bytes-slice start end b)",
            "(shift-left k x)",
            "(text, then path)",
            "(take n xs)",
            "(map-put k v m)",
        ] {
            assert!(INSTRUCTIONS.contains(want), "{want} missing");
        }
    }

    #[test]
    fn instructions_mention_networking() {
        for want in [
            "tcp-connect",
            "--allow-net",
            "std.http",
            "net.not_allowed",
            "net.*",
            "task net http.",
            "empty Bytes = EOF",
            "(Busy)",
            "last drop",
            "reader-line-max",
            "(BadRequest why)",
            "net.bad_port",
            "listen only on loopback",
            "(HttpResponse status reason headers body)",
            "(UnsupportedScheme)",
            "(client-with (None) 5 16777216 4)",
            "(InsecureRedirect)",
            "(Tls e)",
            "tls-connect",
            "(tls-connect name extra-ca conn)",
            "TlsError",
            "https",
            "no insecure",
            "tls-connect-within ms extra-ca host port",
            "stream-read",
            "(reader s)",
            "write-string text s",
        ] {
            assert!(INSTRUCTIONS.contains(want), "{want} missing");
        }
        for stale in [
            "in progress",
            "(reader c)",
            "write-string s c",
            "https is (UnsupportedScheme)",
        ] {
            assert!(!INSTRUCTIONS.contains(stale), "{stale}");
        }
    }

    #[test]
    fn check_and_define_describe_requires_and_modular_proofs() {
        let dir = tempfile::Builder::new()
            .prefix("alang-mcp-server-desc-")
            .tempdir()
            .unwrap();
        let s = AlangServer::new(Worker::open(dir.path().join("code.db")).unwrap());
        let tools = s.tool_router.list_all();
        let description = |name: &str| {
            tools
                .iter()
                .find(|t| t.name == name)
                .and_then(|t| t.description.as_deref())
                .unwrap_or_else(|| panic!("no description for {name}"))
                .to_string()
        };
        let check = description("check");
        for want in [
            "`method: modular`",
            "`callees`",
            "spec.precondition",
            "check.preconditions_unchecked",
            "check.not_a_property",
        ] {
            assert!(check.contains(want), "check: {want} missing");
        }
        assert!(description("define").contains("(requires NAME"), "define");
    }

    /// V8's effect laws and conformances, and std's Fs at the edge, in the tool descriptions.
    #[test]
    fn descriptions_cover_effect_laws_conformances_and_fs() {
        let dir = tempfile::Builder::new()
            .prefix("alang-mcp-server-desc-")
            .tempdir()
            .unwrap();
        let s = AlangServer::new(Worker::open(dir.path().join("code.db")).unwrap());
        let tools = s.tool_router.list_all();
        let description = |name: &str| {
            tools
                .iter()
                .find(|t| t.name == name)
                .and_then(|t| t.description.as_deref())
                .unwrap_or_else(|| panic!("no description for {name}"))
                .to_string()
        };
        for (tool, wants) in [
            (
                "define",
                &[
                    "(law NAME",
                    "(conforms HANDLER EFFECT)",
                    "effect.law_effects",
                    "model handler",
                ][..],
            ),
            ("update", &["conformance rows"][..]),
            (
                "view",
                &["\"laws\"", "\"conformances\"", "\"conforms\""][..],
            ),
            ("ls", &["\"effect law\""][..]),
            ("check", &["conformance rows"][..]),
            (
                "todo",
                &["effect.law_effects", "conforms.*", "pending row"][..],
            ),
            ("eval", &["with-real-fs"][..]),
            ("build", &["with-real-fs"][..]),
            ("typeof", &["with-real-fs"][..]),
        ] {
            let d = description(tool);
            for want in wants {
                assert!(d.contains(want), "{tool}: {want} missing");
            }
        }
    }

    #[test]
    fn instructions_mention_requires_and_modular_proofs() {
        for want in [
            "(requires NAME (fn (args) cond))",
            "callers must ensure it",
            "props are checked only where it holds",
            "modular via callees' proved props",
        ] {
            assert!(INSTRUCTIONS.contains(want), "{want} missing");
        }
    }

    #[test]
    fn instructions_mention_the_b1_builtins() {
        for want in [
            "#x\"00ff\"",
            "#-inf  \"text\"",
            "String Bytes Unit",
            "int.bad_shift",
            "int.*",
            "task.*",
            "random-seed",
            "generate seeds in properties",
            "powf (Float power",
            "eval.bad_byte",
        ] {
            assert!(INSTRUCTIONS.contains(want), "{want} missing");
        }
    }

    #[test]
    fn instructions_mention_refines() {
        assert!(INSTRUCTIONS.contains("(refines "), "{INSTRUCTIONS}");
        assert!(INSTRUCTIONS.contains("via"));
        assert!(INSTRUCTIONS.lines().count() <= 65);
    }

    /// TH1's one clause on holes, in the step 3 line; the example is in `fill`'s description.
    #[test]
    fn instructions_mention_holes_and_fill() {
        for want in ["`fill", "?name", "eval.hole"] {
            assert!(INSTRUCTIONS.contains(want), "{want} missing");
        }
        assert_eq!(INSTRUCTIONS.lines().count(), INSTRUCTIONS_LINES_BEFORE_S1);
    }

    #[test]
    fn fill_describes_its_example_and_reply() {
        let dir = tempfile::Builder::new()
            .prefix("alang-mcp-server-fill-")
            .tempdir()
            .unwrap();
        let s = AlangServer::new(Worker::open(dir.path().join("code.db")).unwrap());
        let tools = s.tool_router.list_all();
        let d = tools
            .iter()
            .find(|t| t.name == "fill")
            .and_then(|t| t.description.as_deref())
            .expect("no description for fill");
        for want in [
            "(def inc : (-> Int Int) (fn (x) (+ x ?)))",
            "fill {name: \"inc\", hole: \"1\", source: \"1\"}",
            "replaced everywhere",
            "dependents out of `todo`",
            "same reply as `update`",
        ] {
            assert!(d.contains(want), "{want} missing");
        }
    }
}
