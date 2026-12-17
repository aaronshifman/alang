//! The tools, as pure functions from parameters to JSON. Each runs on the worker with the
//! codebase in hand; `route` maps a tool name and raw JSON input to one of them, and logs the
//! call. `eval`, `debug_start`, `debug_step`, `debug_eval`, `debug_watch`, `debug_snapshot`,
//! `debug_rewind`, `debug_fork` and `debug_redefine` answer later: each prepares on the worker and runs off it
//! (`eval` on the pool, a debug command on its session's thread).

use std::collections::{BTreeMap, HashMap, HashSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use alang_check::adequacy::AdequacyConfig;

use alang_check::{
    CheckConfig, CheckResult, Evidence, Proof, ProofStatus, Scope, Seed, Status, UncheckedCaller,
};
use alang_interp::sandbox::Sandbox;
use alang_interp::{
    Config, EvalOutcome, Evaluated, FsPolicy, Halt, NetPolicy, Prepared, expansion, prepare_eval,
};
use alang_store::{
    Builtin, Codebase, HCore, Hash, HoleInfo, Item, Kind, Lib, Listing, LogEntry, MemberRef, Moved,
    Note, Stale, TodoItem,
};
use alang_syntax::{Diagnostic, parse_eval};
use alang_types::type_text;
use rmcp::schemars::JsonSchema;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::debug;
use crate::worker::{Answer, Back, Done, Msg, Reply, State, crashed, serve_run};

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DefineParams {
    /// One or more top-level forms (`(data …)`, `(def …)`, `(spec …)`, `(law …)`,
    /// `(refines …)`, `(assume-total NAME)`), all new names (an assumption may be defined again
    /// to re-affirm it). They may refer to each other and to anything already defined.
    /// Optional leading `(namespace NS)` and `(use NS)` directives put the new names in `NS`
    /// and say where to look up names. Use `update` to change an existing name.
    pub source: String,
    /// Do everything the call does (checks included) and reply the same, with
    /// `"dry_run": true`, but keep nothing: no change to the codebase, and open debug sessions
    /// stay usable. It holds the image's write lock until its checks finish, so another
    /// writer may get SQLITE_BUSY meanwhile.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub dry_run: bool,
    /// Return full 64-hex hashes instead of the shortest unambiguous prefixes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_hashes: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct UpdateParams {
    /// The full current name of the data type, definition or law to replace, e.g. `geo.area`;
    /// for a spec, the name of its target.
    pub name: String,
    /// Exactly one form, `(data …)`, `(def …)`, `(spec …)`, `(law …)` or `(assume-total NAME)`
    /// (re-affirms NAME's assumption), that defines `name` (a spec names its target). An
    /// optional leading `(namespace NS)` must be `name`'s namespace, and `(use NS)` directives
    /// say where else to look up names. Dependents are re-checked against it; those that no
    /// longer check, or whose type changes, go to the todo list.
    pub source: String,
    /// Do everything the call does (checks included) and reply the same, with
    /// `"dry_run": true`, but keep nothing: no change to the codebase, and open debug sessions
    /// stay usable. It holds the image's write lock until its checks finish, so another
    /// writer may get SQLITE_BUSY meanwhile.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub dry_run: bool,
    /// Return full 64-hex hashes instead of the shortest unambiguous prefixes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_hashes: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct FillParams {
    /// The full current name of the definition that holds the hole, e.g. `geo.area`.
    pub name: String,
    /// The hole: its number as `todo` and `view` show it (`1` or `?1`) or its name (`acc` or
    /// `?acc` for `?acc`).
    pub hole: String,
    /// The expression to put in its place, written as in `view`'s source; it may hold holes
    /// itself.
    pub source: String,
    /// Do everything the call does (checks included) and reply the same, with
    /// `"dry_run": true`, but keep nothing: no change to the codebase, and open debug sessions
    /// stay usable. It holds the image's write lock until its checks finish, so another
    /// writer may get SQLITE_BUSY meanwhile.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub dry_run: bool,
    /// Return full 64-hex hashes instead of the shortest unambiguous prefixes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_hashes: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct PatchParams {
    /// The full current name of the definition or law to edit, e.g. `geo.area`.
    pub name: String,
    /// The node to replace, as errors and `debug_frames` print it, e.g.
    /// `area/body/fn-body/arm[1]/rhs`; it must name an expression.
    pub path: String,
    /// One expression to put there, written as in `view`'s source; it may hold holes.
    pub source: String,
    /// The hash (prefix) `view` or `context` showed for `name`; refused with `patch.stale`
    /// if `name` has changed since, `patch.bad_at` if it is not a hash prefix.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub at: Option<String>,
    /// Do everything the call does (checks included) and reply the same, with
    /// `"dry_run": true`, but keep nothing: no change to the codebase, and open debug sessions
    /// stay usable. It holds the image's write lock until its checks finish, so another
    /// writer may get SQLITE_BUSY meanwhile.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub dry_run: bool,
    /// Return full 64-hex hashes instead of the shortest unambiguous prefixes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_hashes: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct EvalParams {
    /// An expression to type-check and run against the current definitions, e.g. `(length xs)`,
    /// optionally after `(namespace NS)` and `(use NS)` directives that say where to look up
    /// names.
    pub expr: String,
    /// The most interpreter steps to run before failing with `eval.budget_exceeded`
    /// (default and maximum 1000000000).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_steps: Option<u64>,
    /// The most wall-clock milliseconds to run before failing with `eval.timeout`
    /// (default 5000, at most 60000).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub timeout_ms: Option<u64>,
    /// Chooses the scheduler's interleaving: a non-negative integer, as a number or (above
    /// 2^53) a string of digits. The same seed gives the same run (default 0).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seed: Option<SeedParam>,
    /// `virtual` (default): time stands still while tasks run and jumps to the next timer when
    /// all wait, so `sleep` costs nothing. `real`: wall time, so `sleep` really waits.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub clock: Option<ClockParam>,
}

/// Which clock a run's `sleep`, `now-ms`, `wall-ms` and `timeout` read.
#[derive(Debug, Clone, Copy, Deserialize, Serialize, JsonSchema, PartialEq, Eq)]
#[schemars(crate = "rmcp::schemars")]
#[serde(rename_all = "lowercase")]
pub enum ClockParam {
    /// Time stands still while tasks run and jumps to the next timer when all wait (default).
    Virtual,
    /// Wall time: `sleep` really waits.
    Real,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct TypeofParams {
    /// An expression to type-check against the current definitions, optionally after
    /// `(namespace NS)` and `(use NS)` directives that say where to look up names. It is not run.
    pub expr: String,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct NameParams {
    /// The data type or definition to look up: a current full name (`length`, `geo.area`), the
    /// display name of an old or unnamed version (`length#1a2b3c4d`), or a hash prefix as
    /// results show it (8+ hex, `#prefix`, a full 64-digit hash too: member 0 of its group;
    /// `prefix:N` for member N of a recursive group).
    pub name: String,
    /// Return full 64-hex hashes instead of the shortest unambiguous prefixes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_hashes: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct FindParams {
    /// A type in parentheses, e.g. `(-> (List a) Int)`: returns the current definitions whose
    /// type can be instantiated to it. Type variables in the pattern match any type the
    /// definition allows. Type names resolve as in `define`: a unique short name such as `Shape`
    /// or `List` is enough. Builtins that match are listed under `builtins`.
    /// A bare word is a name search instead: every current name containing it (case-sensitive),
    /// marked `"matched": "name"`; a bare capitalised type name such as `Int` searches both, type
    /// matches first. A lone type variable must be parenthesised to search by type, e.g.
    /// `(forall (a) a)`, since a bare lowercase word is a name search.
    /// A pattern starting with `lib.` includes libraries.
    /// With `docs`, plain text to look for in notes instead.
    pub pattern: String,
    /// Search note text for `pattern` (case-sensitive) instead of matching types. Matching items
    /// list the ids of the matching notes in `matched_notes`; use `notes` to read them.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub docs: bool,
    /// Only names in this namespace, at any depth; inside an internal namespace, its hidden
    /// names too (in a library, `kinds` lists them).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub namespace: Option<String>,
    /// Also list names under `lib.`, hidden by default (a library's own dependencies,
    /// `lib.NAME.lib.…`, stay hidden unless `namespace` is inside one).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub include_libs: bool,
    /// Only these kinds: `term`, `data`, `effect`, `spec`, `law`, `assumption`, and
    /// `internal` for internal names. By default, names under `lib.` show only terms, data
    /// types and effects, not internal names, and `hidden` counts the rest (DX1).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kinds: Option<Vec<ListKind>>,
    /// Return full 64-hex hashes instead of the shortest unambiguous prefixes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_hashes: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct LsParams {
    /// Only list names starting with this prefix. Omit it to list every current name.
    /// A prefix starting with `lib.` includes libraries.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub prefix: Option<String>,
    /// Only names in this namespace, at any depth; inside an internal namespace, its hidden
    /// names too (in a library, `kinds` lists them).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub namespace: Option<String>,
    /// Also list names under `lib.`, hidden by default (a library's own dependencies,
    /// `lib.NAME.lib.…`, stay hidden unless `namespace` is inside one).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub include_libs: bool,
    /// Only these kinds: `term`, `data`, `effect`, `spec`, `law`, `assumption`, and
    /// `internal` for internal names. By default, names under `lib.` show only terms, data
    /// types and effects, not internal names, and `hidden` counts the rest (DX1).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kinds: Option<Vec<ListKind>>,
    /// Return full 64-hex hashes instead of the shortest unambiguous prefixes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_hashes: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct HistoryParams {
    /// A name, current or former, or a hash prefix (8+ hex, `#prefix`, `prefix:N`): the
    /// history of its member's current name. Returns every change to what that name pointed
    /// at, oldest first.
    pub name: String,
    /// Return full 64-hex hashes instead of the shortest unambiguous prefixes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_hashes: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct RenameParams {
    /// The current name. A name whose last segment starts with an uppercase letter (`geo.Shape`)
    /// is a data type; anything else is a definition. A data type can only be renamed within its
    /// namespace.
    pub old: String,
    /// The new name, of the same kind as `old` (capitalised for a data type, not for a
    /// definition). Hashes don't change; sources that mention `old` are rewritten.
    pub new: String,
    /// `term`, `data` or `effect`: what `old` is. Optional; by default it comes from `old`'s
    /// last segment, as above.
    #[serde(default)]
    pub kind: Option<String>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct RenameNamespaceParams {
    /// The namespace to move, e.g. `geo`: every name in `geo`, at any depth.
    pub old: String,
    /// Where to move it, e.g. `shapes`. No name may exist there yet.
    pub new: String,
}

#[derive(Debug, Clone, Default, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct TodoParams {}

/// `assumptions` takes no arguments.
#[derive(Debug, Clone, Default, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct AssumptionsParams {}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct UnassumeParams {
    /// The definition whose `(assume-total NAME)` claim to remove, e.g. `geo.down`.
    pub name: String,
    /// Return full 64-hex hashes instead of the shortest unambiguous prefixes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_hashes: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct NotesParams {
    /// A current data type or definition name, or a unique short name for one.
    pub name: String,
    /// Return full 64-hex hashes instead of the shortest unambiguous prefixes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_hashes: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct NoteAddParams {
    /// A current data type or definition name.
    pub name: String,
    /// The note: rationale, invariants, gotchas, anything a later reader should know. At most
    /// 16 KiB. Other readers see only that notes exist until they ask for them.
    pub text: String,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct NoteEditParams {
    /// A current data type or definition name.
    pub name: String,
    /// The note's id, from `notes`.
    pub id: u32,
    /// The replacement text. Editing marks the note as checked against the current version.
    pub text: String,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct NoteDeleteParams {
    /// A current data type or definition name.
    pub name: String,
    /// The note's id, from `notes`. Ids are not reused.
    pub id: u32,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct BuildParams {
    /// The current definition to compile as the program's entry point. Its type must be
    /// `(-> Unit Unit)`.
    pub main: String,
    /// Where to write the executable. A relative path is resolved against the codebase file's
    /// directory.
    pub output: String,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct LibInstallParams {
    /// A bundle directory written by `alang lib pack`: an absolute path, or one relative to the
    /// codebase file's directory; or `builtin` for the std library built into this server.
    pub bundle: String,
    /// Where to mount it; default `lib.NAME`. Mounted names are read-only.
    #[serde(default, rename = "as", skip_serializing_if = "Option::is_none")]
    pub mount: Option<String>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct LibUpgradeParams {
    /// The top-level mount to upgrade, e.g. `lib.geo`.
    pub mount: String,
    /// The new version's bundle directory: an absolute path, or one relative to the codebase
    /// file's directory; or `builtin` for the std library built into this server.
    pub bundle: String,
    /// Report what would change without changing anything.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub dry_run: bool,
    /// Return full 64-hex hashes instead of the shortest unambiguous prefixes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_hashes: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct LibRemoveParams {
    /// The top-level mount to remove.
    pub mount: String,
    /// Remove it even though code uses it; that code goes to todo (`lib.removed`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub force: bool,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugStartParams {
    /// An expression to run paused, as `eval` would run it (with optional `(namespace NS)` and
    /// `(use NS)` directives). Give exactly one of `expr` and `replay`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expr: Option<String>,
    /// Replay a property's most recent failing check, paused at the property's entry with the
    /// counterexample bound. Give exactly one of `expr` and `replay`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub replay: Option<ReplayParams>,
    /// The most interpreter steps the session may run, paused time aside (default and maximum
    /// 1000000000, clamped to 1..=1000000000).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_steps: Option<u64>,
    /// The most milliseconds the session may run, not counting time spent paused (default
    /// 5000, clamped to 1..=60000).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub timeout_ms: Option<u64>,
    /// Chooses the scheduler's interleaving, as `eval`'s `seed` does (default 0; a replay
    /// keeps its trial's seed unless one is given).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seed: Option<SeedParam>,
    /// Only `virtual`: a session runs on the virtual clock.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub clock: Option<ClockParam>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct ReplayParams {
    /// A law, or a spec property as `target/prop`, whose last check failed.
    pub property: String,
    /// For a spec property: the definition it failed against (default: the spec's current
    /// implementation). A law takes none.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub implementation: Option<String>,
}

/// How far `debug_step` runs.
#[derive(Debug, Clone, Copy, Deserialize, Serialize, JsonSchema)]
#[serde(rename_all = "lowercase")]
#[schemars(crate = "rmcp::schemars")]
pub enum StepMode {
    /// To the next point where a source expression (a call, `let`, `if`, `match`, a function
    /// body) begins, in any task.
    Step,
    /// Like `step`, but runs through the calls the current expression makes.
    Next,
    /// Until the current frame returns; reports the value it returned.
    Finish,
    /// Until a breakpoint, a fault or the end.
    Continue,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugStepParams {
    /// The session id from `debug_start`.
    pub session: u64,
    pub mode: StepMode,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugBreakParams {
    /// A node path in a definition, as locations and errors print paths
    /// (`f/body/fn-body/then/arg[1]`); a bare definition name (`geo.area`) stops on every entry.
    pub path: String,
    /// A pure Bool expression over the frame's locals: the session stops there only when it is
    /// true.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub when: Option<String>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugUnbreakParams {
    /// The breakpoint's id, from `debug_break` or `debug_breaks`.
    pub id: u32,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugBreaksParams {
    /// A session id from `debug_start`: also list that session's watches.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub session: Option<u64>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugSessionParams {
    /// The session id from `debug_start`.
    pub session: u64,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugEvalParams {
    /// The session id from `debug_start`.
    pub session: u64,
    /// The frame to evaluate in, counted from the task's innermost frame (0), as `debug_frames`
    /// numbers them (`frame`).
    pub frame: usize,
    /// The task whose frame it is (default: the task the session is paused in).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub task: Option<u32>,
    /// A pure expression over the frame's locals and the current definitions. It may raise
    /// exceptions, loop and use local state, but not do io or async, perform a declared effect
    /// (unless it handles it itself), or write to a Ref or Array that existed before it
    /// (`debug.eval_effect`).
    pub expr: String,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugWatchParams {
    /// The session id from `debug_start`.
    pub session: u64,
    /// The frame to evaluate `expr` in, as `debug_eval`'s (default 0, the innermost).
    #[serde(default)]
    pub frame: usize,
    /// The task whose frame it is (default: the task the session is paused in).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub task: Option<u32>,
    /// An expression giving a Ref or Array the program holds, typed and evaluated as
    /// `debug_eval`'s.
    pub expr: String,
    /// Watch only this element of the Array (from 0).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub index: Option<usize>,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugUnwatchParams {
    /// The session id from `debug_start`.
    pub session: u64,
    /// The watch's id, from `debug_watch` or `debug_breaks`.
    pub id: u32,
}

#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugSnapshotParams {
    /// The session id from `debug_start`.
    pub session: u64,
    /// The snapshot's name: 1–64 letters, digits, `_`, `.` or `-` (default: the next of `s1`,
    /// `s2`, … not in use).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
}

/// A session's snapshot by name: `debug_rewind`'s and `debug_drop`'s parameters.
#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugSnapshotRefParams {
    /// The session id from `debug_start`.
    pub session: u64,
    /// The name of one of the session's snapshots, from `debug_snapshot` or `debug_snapshots`.
    pub snapshot: String,
}

/// `debug_fork`'s parameters (D2b A10, A13 (a)).
#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugForkParams {
    /// The session id of the parent, from `debug_start` (or `debug_fork`).
    pub session: u64,
    /// The name of one of the parent's snapshots, from `debug_snapshot` or `debug_snapshots`.
    pub snapshot: String,
    /// Locals of the paused frame to override in the fork, each with an expression typed in that
    /// frame as `debug_eval`'s, of exactly the local's type.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub set: Option<BTreeMap<String, String>>,
}

/// `debug_redefine`'s parameters (D2c A15, B13).
#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct DebugRedefineParams {
    /// The session id from `debug_start` (or `debug_fork`).
    pub session: u64,
    /// The current name of the `def` term to redefine, e.g. `geo.area`.
    pub name: String,
    /// The new definition: a `def` form naming it (in full or relative to its namespace), as
    /// `update` takes it.
    pub source: String,
    /// Also `update` the codebase with `source` once the session has taken it (`commit: true`):
    /// this session stays usable, every other one goes stale. A refused update changes nothing,
    /// and the redefinition stays this session's only.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub commit: Option<bool>,
    /// Return full 64-hex hashes in `commit`'s `moved` instead of the shortest unambiguous
    /// prefixes. The `#` member texts (`hash`, `redirects`) stay short either way.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub full_hashes: Option<bool>,
}

pub(crate) fn one(d: Diagnostic) -> Vec<Diagnostic> {
    vec![d]
}

/// The most bytes of source `define`, `update`, `eval` and `typeof` accept.
pub const MAX_SOURCE: usize = 1 << 20;

/// Refuses source longer than [`MAX_SOURCE`] with `mcp.too_large`.
pub(crate) fn bounded(what: &str, src: &str) -> Result<(), Vec<Diagnostic>> {
    if src.len() > MAX_SOURCE {
        return Err(one(Diagnostic::new(
            "mcp.too_large",
            format!(
                "`{what}` is {} bytes, more than the limit of {MAX_SOURCE}",
                src.len()
            ),
        )
        .hint("split the source into smaller calls")));
    }
    Ok(())
}

/// A member as `HASH` (member 0) or `HASH:N`: the forms the lookup tools accept.
fn member_ref(m: &MemberRef) -> String {
    if m.idx == 0 {
        m.hash.to_string()
    } else {
        format!("{}:{}", m.hash, m.idx)
    }
}

/// An item; `index` only for a member other than its group's first (A1 T9).
fn item_json(i: &Item) -> Value {
    let mut v = json!({
        "kind": i.kind.as_str(),
        "name": i.name,
        "hash": i.hash.to_string(),
        "type": i.type_text,
    });
    if i.idx != 0 {
        v["index"] = json!(i.idx);
    }
    if i.notes > 0 {
        v["notes"] = json!(i.notes);
    }
    if !i.matched_notes.is_empty() {
        v["matched_notes"] = json!(i.matched_notes);
    }
    v
}

fn note_json(n: &Note) -> Value {
    json!({
        "id": n.id,
        "created": n.created,
        "at": member_ref(&n.at),
        "stale": n.stale,
        "text": n.text,
    })
}

fn items_json(items: &[Item]) -> Value {
    json!({ "items": items.iter().map(item_json).collect::<Vec<_>>() })
}

fn moved_json(m: &Moved) -> Value {
    let mut v = json!({
        "kind": m.kind.as_str(),
        "name": m.name,
        "old": m.old.as_ref().map(member_ref),
        "new": member_ref(&m.new),
    });
    if let (Some(o), Some(n)) = (&m.old_type, &m.new_type) {
        v["old_type"] = json!(o);
        v["new_type"] = json!(n);
    }
    v
}

/// A todo entry, with `holes` when it is a `type.hole` entry (TH1).
fn todo_json(t: &TodoItem) -> Value {
    let mut v = json!({ "kind": t.kind.as_str(), "name": t.name, "reason": t.reason });
    if !t.holes.is_empty() {
        v["holes"] = holes_json(&t.holes);
    }
    if let Some(f) = &t.fix {
        v["fix"] = json!({ "patch": f });
    }
    v
}

/// Hole reports (TH1), each `{label, number, name, paths, spans, expected, effects, locals,
/// candidates}`.
fn holes_json(holes: &[HoleInfo]) -> Value {
    json!(
        holes
            .iter()
            .map(|h| json!({
                "label": h.label,
                "number": h.number,
                "name": h.name,
                "paths": h.paths,
                "spans": h.spans.iter().map(|s| json!({
                    "start": s.start,
                    "end": s.end,
                    "line": s.line,
                    "column": s.column,
                })).collect::<Vec<_>>(),
                "expected": h.expected,
                "effects": h.effects,
                "locals": h.locals.iter().map(|(n, t)| json!({ "name": n, "type": t })).collect::<Vec<_>>(),
                "candidates": h.candidates,
            }))
            .collect::<Vec<_>>()
    )
}

/// A kind and a name, as `{kind, name}`.
fn named_json((k, n): &(Kind, String)) -> Value {
    json!({ "kind": k.as_str(), "name": n })
}

/// An upgrade's report (namespaces spec §5.5), for the `lib_upgrade` tool and `alang lib upgrade`.
pub fn upgrade_json(u: &alang_store::Upgrade) -> Value {
    json!({
        "changed": u.changed.iter().map(|c| json!({
            "kind": c.kind.as_str(),
            "name": c.name,
            "old_type": c.old_type,
            "new_type": c.new_type,
        })).collect::<Vec<_>>(),
        "added": u.added.iter().map(named_json).collect::<Vec<_>>(),
        "removed": u.removed.iter().map(named_json).collect::<Vec<_>>(),
        "moved": u.moved.iter().map(moved_json).collect::<Vec<_>>(),
        "todo": u.todo.iter().map(todo_json).collect::<Vec<_>>(),
        "cleared": u.cleared.iter().map(named_json).collect::<Vec<_>>(),
    })
}

fn log_json(e: &LogEntry) -> Value {
    json!({
        "kind": e.kind.as_str(),
        "name": e.name,
        "old": e.old.as_ref().map(member_ref),
        "new": e.new.as_ref().map(member_ref),
        "cause": e.cause,
    })
}

#[derive(Debug, Clone, Default, Deserialize, Serialize, JsonSchema)]
#[schemars(crate = "rmcp::schemars")]
pub struct CheckParams {
    /// A definition with a spec, one property (`name/prop`), or a law. Omit it to check
    /// everything.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    /// Generated inputs to try per property (default 100; clamped to 1..=100000).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trials: Option<u32>,
    /// An integer seed (a number, or a string of digits), or the string "random". By default
    /// the seed comes from the code's hashes, so the same code always gets the same verdict.
    /// Results give the `seed` as a string of digits, which can be passed back to reproduce
    /// them. Does not apply to `adequacy`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub seed: Option<SeedParam>,
    /// Mutate the implementation and report which mutants the properties fail to kill
    /// (needs `name`). Nothing is changed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub adequacy: Option<bool>,
    /// For a law's adequacy: the definition to mutate.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
    /// Instead of random trials, run each property on every input up to a size n, for n = 0, 1,
    /// 2, … until its share of the time runs out. Results then have `evidence: "exhaustive"`,
    /// the `bound` n reached, and `complete` when that is every input there is. Default false.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exhaustive: Option<bool>,
    /// Also try to prove each property with an SMT solver (z3; `ALANG_SMT`): pure, total,
    /// first-order Int/Bool/Char/data code, with structural induction. A property that can't
    /// be proved keeps its sampled evidence. Each result then has `proof`: `status` (proved,
    /// refuted, unknown, timeout, not_attempted, no_solver or vacuous), with `method`
    /// (`modular`, with `callees`, when it used callees' proved props; then `by` only for an
    /// induction, e.g. `induction on xs`), `solver`, `assumptions` (assume-total names it rests
    /// on) and `reason` where they apply. Calls in the implementation of each spec being
    /// checked that may break a callee's `requires` get a `spec.precondition` warning.
    /// `not_attempted`: `reason` names the first construct outside the fragment; `unknown`: the
    /// solver could not decide; `timeout`: out of time (`cancelled` when halted); `vacuous`:
    /// its requires rows can never hold together (never cached), and a proved proof's `reason`
    /// is a note when that was undecided (that proof is not cached). A `check.smt_mismatch`
    /// warning is an alang bug: the sampled evidence stands. A proof is cached; a proved pass
    /// has `evidence: "proved"`. Does not apply to `adequacy`. Default false.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub prove: Option<bool>,
}

/// A seed as given: a number, or text (digits, or for `check` `"random"`).
#[derive(Debug, Clone, Deserialize, Serialize, JsonSchema)]
#[serde(untagged)]
#[schemars(crate = "rmcp::schemars")]
pub enum SeedParam {
    Int(u64),
    Text(String),
}

/// A result's `proof` (V5, A13): its status, and the details that apply. A modular proof (V6
/// A8) has `method: "modular"` and its `callees`, with `by` saying how its query was
/// discharged when that was an induction.
fn proof_json(p: &Proof) -> Value {
    let mut v = json!({ "status": p.status.as_str() });
    if p.callees.is_empty() {
        if let Some(m) = &p.method {
            v["method"] = json!(m);
        }
    } else {
        v["method"] = json!("modular");
        v["callees"] = json!(p.callees);
        if let Some(m) = p.method.as_deref().filter(|m| *m != "smt") {
            v["by"] = json!(m);
        }
    }
    if let Some(s) = &p.solver {
        v["solver"] = json!(s);
    }
    if !p.assumptions.is_empty() {
        v["assumptions"] = json!(p.assumptions);
    }
    if let Some(r) = &p.reason {
        v["reason"] = json!(r);
    }
    v
}

fn checks_json(rs: &[CheckResult]) -> Value {
    json!(
        rs.iter()
            .map(|r| {
                let mut v = check_json(r);
                if let Some(p) = &r.proof {
                    v["proof"] = proof_json(p);
                }
                v
            })
            .collect::<Vec<_>>()
    )
}

fn check_json(r: &CheckResult) -> Value {
    json!({
        "property": r.property,
        "status": r.status.as_str(),
        "counterexample": r.counterexample,
        "fault": r.fault,
        // A string: JSON numbers lose precision above 2^53.
        "seed": r.seed.to_string(),
        "trials": r.trials,
        "discarded": r.discarded,
        "warnings": r.warnings.iter().map(|w| json!({ "code": w.code, "message": w.message })).collect::<Vec<_>>(),
        "drifted": r.drifted,
        "evidence": r.evidence.map(Evidence::as_str),
        "bound": r.evidence.and_then(Evidence::bound),
        "complete": r.evidence.is_some_and(Evidence::complete),
    })
}

fn lock_json(v: &alang_store::LockView) -> Value {
    let mut j = json!({
        "state": v.state.as_str(),
        "approved_source": v.approved_source,
        "moved_helpers": v.moved_helpers,
    });
    if v.helpers_unknown {
        j["helpers_unknown"] = json!(true);
    }
    j
}

/// A mutation's checks: the results, or why none could run (the text `checks_value` puts in
/// its single `unchecked` entry).
pub type MutationChecks = Result<Vec<CheckResult>, String>;

/// What `define` did, and the checks it triggered.
#[derive(Debug, Clone)]
pub struct DefineReport {
    pub defined: alang_store::Defined,
    pub checks: MutationChecks,
    /// A dry run's: nothing was kept (W1a).
    pub dry_run: bool,
}

/// What `update` did, and the checks it triggered.
#[derive(Debug, Clone)]
pub struct UpdateReport {
    pub updated: alang_store::Updated,
    pub checks: MutationChecks,
    /// A dry run's: nothing was kept (W1a).
    pub dry_run: bool,
}

/// The `checks` of a mutation's reply. A check that errors or panics must not fail the
/// mutation that already committed, so it becomes one `unchecked` entry saying why.
pub fn checks_value(checks: &MutationChecks) -> Value {
    let fault = match checks {
        Ok(rs) => return checks_json(rs),
        Err(fault) => fault,
    };
    json!([{
        "property": null,
        "status": "unchecked",
        "counterexample": null,
        "fault": fault,
        "seed": "0",
        "trials": 0,
        "discarded": null,
        "warnings": [],
        "drifted": false,
        "evidence": null,
        "bound": null,
        "complete": false,
    }])
}

/// The checker settings of a mutation's checks: the default, with `State::check_time`'s
/// override.
fn mutation_check_config(st: &State) -> CheckConfig {
    let default = CheckConfig::default();
    CheckConfig {
        time: st.check_budget(default.time),
        ..default
    }
}

/// Runs the properties a mutation left without a cached result, and returns the cached results
/// of those `scope` touched. Never fails: a checker error or panic is the `Err` text.
fn run_mutation_checks(cb: &mut Codebase, scope: &Scope, cfg: &CheckConfig) -> MutationChecks {
    caught(catch_unwind(AssertUnwindSafe(|| {
        alang_check::check(cb, scope, cfg)
    })))
}

/// `run_mutation_checks` on the worker's codebase.
fn mutation_checks_report(st: &mut State, scope: Scope) -> MutationChecks {
    let cfg = mutation_check_config(st);
    run_mutation_checks(&mut st.cb, &scope, &cfg)
}

/// The names a define touched, for its checks.
fn defined_scope(d: &alang_store::Defined) -> Scope {
    Scope::touched(d.items.iter().map(|i| (i.kind, i.name.as_str())))
}

/// The names an update or a fill of `name` touched, for its checks.
fn updated_scope(u: &alang_store::Updated, name: &str) -> Scope {
    Scope::touched(
        u.moved
            .iter()
            .map(|m| (m.kind, m.name.clone()))
            .chain([(Kind::Term, name.to_string())]),
    )
}

/// Runs `mutate` and then the checks it leaves pending inside a savepoint that is always
/// rolled back (W1a §1, `Codebase::dry_run`): the real call's result and checks, or its
/// errors, with nothing kept. It never calls `State::changed`, so the generation, the
/// expansion cache and open debug sessions stay as they are, and it leaves `failed_defines`
/// alone (A1 D-2 remembers only real calls).
fn dry<R>(
    st: &mut State,
    mutate: impl FnOnce(&mut Codebase) -> Result<R, Vec<Diagnostic>>,
    touched: impl FnOnce(&R) -> Scope,
) -> Result<(R, MutationChecks), Vec<Diagnostic>> {
    let cfg = mutation_check_config(st);
    st.cb.dry_run(|cb| {
        let r = mutate(cb)?;
        let checks = run_mutation_checks(cb, &touched(&r), &cfg);
        Ok((r, checks))
    })
}

/// A checker run's outcome as `MutationChecks`: a diagnostic or a panic becomes the fault text.
fn caught(r: std::thread::Result<Result<Vec<CheckResult>, Diagnostic>>) -> MutationChecks {
    match r {
        Ok(Ok(rs)) => Ok(rs),
        Ok(Err(d)) => Err(format!("{}: {}", d.code, d.message)),
        Err(_) => Err("internal: the checker panicked".to_string()),
    }
}

/// Defines `p.source` and runs the checks it left pending.
pub fn define_report(st: &mut State, p: DefineParams) -> Result<DefineReport, Vec<Diagnostic>> {
    bounded("source", &p.source)?;
    if p.dry_run {
        let (defined, checks) = dry(st, |cb| cb.define(&p.source), defined_scope)?;
        return Ok(DefineReport {
            defined,
            checks,
            dry_run: true,
        });
    }
    let defined = match st.cb.define(&p.source) {
        Ok(d) => d,
        Err(ds) => {
            remember_failed(st, &p.source, &ds);
            return Err(ds);
        }
    };
    for i in &defined.items {
        st.failed_defines.remove(&i.name);
    }
    st.changed();
    let checks = mutation_checks_report(st, defined_scope(&defined));
    Ok(DefineReport {
        defined,
        checks,
        dry_run: false,
    })
}

/// Remembers the `def` binders of a failed define batch with its first error (A1 D-2).
fn remember_failed(st: &mut State, source: &str, ds: &[Diagnostic]) {
    let Some(first) = ds.first() else { return };
    let Ok(batch) = alang_syntax::parse_batch(source) else {
        return; // unparsable: no names
    };
    let ns = batch.directives.namespace.clone();
    for f in &batch.forms {
        if let alang_syntax::Form::Top(alang_syntax::TopLevel::Def(d)) = f {
            let full = match &ns {
                Some(ns) if !d.name.contains('.') => format!("{ns}.{}", d.name),
                _ => d.name.clone(),
            };
            st.failed_defines
                .insert(full, format!("{}: {}", first.code, first.message));
        }
    }
}

/// Adds the failed-define hint to each `resolve.unknown_var` naming a remembered binder: an
/// exact match first, else the sorted first `.NAME` suffix match (A1 D-2).
fn explain_failed(failed: &std::collections::HashMap<String, String>, ds: &mut [Diagnostic]) {
    if failed.is_empty() {
        return;
    }
    for d in ds.iter_mut().filter(|d| d.code == "resolve.unknown_var") {
        let Some(name) = d
            .message
            .strip_prefix("unknown variable `")
            .and_then(|s| s.strip_suffix('`'))
        else {
            continue;
        };
        let suffix = format!(".{name}");
        let first = failed.get(name).or_else(|| {
            failed
                .iter()
                .filter(|(k, _)| k.ends_with(&suffix))
                .min_by_key(|(k, _)| k.as_str())
                .map(|(_, v)| v)
        });
        let Some(first) = first else { continue };
        let why = format!("`{name}` was in a define that failed: {first}");
        // The name is the agent's own, from a failed define: the hint now says to fix that
        // define, so renaming to a near miss is no fix even when a did-you-mean follows (W1b).
        d.fix = None;
        d.hint = Some(match d.hint.take() {
            Some(h) => format!("{why}; {h}"),
            None => why,
        });
    }
}

/// Marks each of `entries` (JSON objects for the `(kind, name)`s beside them) whose term is in
/// `inferred` with `effects_inferred: true` (Q1).
fn mark_inferred<'a>(
    entries: &mut Value,
    names: impl IntoIterator<Item = (Kind, &'a str)>,
    inferred: &[String],
) {
    for (v, (kind, name)) in entries.as_array_mut().into_iter().flatten().zip(names) {
        if kind == Kind::Term && inferred.iter().any(|n| n == name) {
            v["effects_inferred"] = json!(true);
        }
    }
}

/// A mutation's warnings, if any, as `out["warnings"]`, each with severity `warning`.
fn put_warnings(out: &mut Value, warnings: &[Diagnostic]) {
    if !warnings.is_empty() {
        out["warnings"] = json!(
            warnings
                .iter()
                .map(|w| with_severity(w, "warning"))
                .collect::<Vec<_>>()
        );
    }
}

/// The `define` tool's reply for a report.
pub fn define_json(r: &DefineReport) -> Value {
    let d = &r.defined;
    let mut out = items_json(&d.items);
    let names = d.items.iter().map(|i| (i.kind, i.name.as_str()));
    mark_inferred(&mut out["items"], names, &d.effects_inferred);
    put_warnings(&mut out, &d.warnings);
    if !d.todo.is_empty() {
        out["todo"] = json!(d.todo.iter().map(todo_json).collect::<Vec<_>>());
    }
    out["checks"] = checks_value(&r.checks);
    if !d.refines.is_empty() {
        out["refines"] = refines_json(&d.refines);
    }
    if r.dry_run {
        out["dry_run"] = json!(true);
    }
    out
}

/// The `define` tool: `define_report` rendered by `define_json`.
pub fn define(st: &mut State, p: DefineParams) -> Reply {
    Ok(define_json(&define_report(st, p)?))
}

fn refines_json(rs: &[alang_store::Refinement]) -> Value {
    json!(
        rs.iter()
            .map(|r| json!({"law": r.law, "mapped": r.mapped}))
            .collect::<Vec<_>>()
    )
}

/// Replaces `p.name`'s definition with `p.source` and runs the checks it left pending.
pub fn update_report(st: &mut State, p: UpdateParams) -> Result<UpdateReport, Vec<Diagnostic>> {
    update_report_keeping(st, p, None)
}

/// As `update_report`, keeping debug session `keep` (if any) open, at the new generation:
/// `debug_redefine`'s commit (D2c A19, B12). Every other session goes stale.
pub(crate) fn update_report_keeping(
    st: &mut State,
    p: UpdateParams,
    keep: Option<u64>,
) -> Result<UpdateReport, Vec<Diagnostic>> {
    bounded("source", &p.source)?;
    // `keep` comes only from `debug_redefine`'s commit, which never sends a dry run.
    debug_assert!(keep.is_none() || !p.dry_run);
    if p.dry_run {
        let (updated, checks) = dry(
            st,
            |cb| cb.update(&p.name, &p.source),
            |u| updated_scope(u, &p.name),
        )?;
        return Ok(UpdateReport {
            updated,
            checks,
            dry_run: true,
        });
    }
    let updated = st.cb.update(&p.name, &p.source)?;
    st.failed_defines.remove(&p.name);
    Ok(updated_report(st, updated, p.name, keep))
}

/// Fills hole `p.hole` of `p.name` with `p.source` (TH1), then as `update_report`.
pub fn fill_report(st: &mut State, p: FillParams) -> Result<UpdateReport, Vec<Diagnostic>> {
    bounded("source", &p.source)?;
    if p.dry_run {
        let (updated, checks) = dry(
            st,
            |cb| cb.fill(&p.name, &p.hole, &p.source),
            |u| updated_scope(u, &p.name),
        )?;
        return Ok(UpdateReport {
            updated,
            checks,
            dry_run: true,
        });
    }
    let updated = st.cb.fill(&p.name, &p.hole, &p.source)?;
    st.failed_defines.remove(&p.name);
    Ok(updated_report(st, updated, p.name, None))
}

/// Patches the expression at `p.path` of `p.name` with `p.source` (W1b), then as
/// `update_report`.
pub fn patch_report(st: &mut State, p: PatchParams) -> Result<UpdateReport, Vec<Diagnostic>> {
    bounded("source", &p.source)?;
    bounded("path", &p.path)?;
    let at = p.at.as_deref();
    if let Some(at) = at {
        bounded("at", at)?;
    }
    if p.dry_run {
        let (updated, checks) = dry(
            st,
            |cb| cb.patch(&p.name, &p.path, &p.source, at),
            |u| updated_scope(u, &p.name),
        )?;
        return Ok(UpdateReport {
            updated,
            checks,
            dry_run: true,
        });
    }
    let updated = st.cb.patch(&p.name, &p.path, &p.source, at)?;
    st.failed_defines.remove(&p.name);
    Ok(updated_report(st, updated, p.name, None))
}

/// The report of an `update`, a `fill` or a `patch` that replaced `name`: runs the checks it left pending.
/// Every open debug session goes stale but `keep` (`State::changed_keeping`).
fn updated_report(
    st: &mut State,
    updated: alang_store::Updated,
    name: String,
    keep: Option<u64>,
) -> UpdateReport {
    st.changed_keeping(keep);
    let checks = mutation_checks_report(st, updated_scope(&updated, &name));
    UpdateReport {
        updated,
        checks,
        dry_run: false,
    }
}

/// The `update` tool's reply for a report.
pub fn update_json(r: &UpdateReport) -> Value {
    let u = &r.updated;
    let mut out = json!({
        "moved": u.moved.iter().map(moved_json).collect::<Vec<_>>(),
        "todo": u.todo.iter().map(todo_json).collect::<Vec<_>>(),
        "checks": checks_value(&r.checks),
    });
    let names = u.moved.iter().map(|m| (m.kind, m.name.as_str()));
    mark_inferred(&mut out["moved"], names, &u.effects_inferred);
    put_warnings(&mut out, &u.warnings);
    if !u.refines.is_empty() {
        out["refines"] = refines_json(&u.refines);
    }
    if r.dry_run {
        out["dry_run"] = json!(true);
    }
    out
}

/// The `update` tool: `update_report` rendered by `update_json`.
pub fn update(st: &mut State, p: UpdateParams) -> Reply {
    Ok(update_json(&update_report(st, p)?))
}

/// The `fill` tool: `fill_report` rendered by `update_json`, as `update` replies.
pub fn fill(st: &mut State, p: FillParams) -> Reply {
    Ok(update_json(&fill_report(st, p)?))
}

/// The `patch` tool: `patch_report` rendered by `update_json`, as `update` replies.
pub fn patch(st: &mut State, p: PatchParams) -> Reply {
    Ok(update_json(&patch_report(st, p)?))
}

/// The call-level `check.no_solver` note (info, V5 A20) when `prove` found no solver for some
/// result: each such result's `proof` says so too.
fn no_solver_note(rs: &[CheckResult]) -> Option<Value> {
    let none = |r: &CheckResult| {
        r.proof
            .as_ref()
            .is_some_and(|p| p.status == ProofStatus::NoSolver)
    };
    if !rs.iter().any(none) {
        return None;
    }
    let d = Diagnostic::new(
        "check.no_solver",
        "no SMT solver: no proof could be attempted this call (cached proofs still count)",
    )
    .hint("set ALANG_SMT to z3's path, or install it (mise install / brew install z3)");
    Some(with_severity(&d, "info"))
}

/// `d` as JSON, with a `severity` (`info`, `warning`) for a diagnostic that is not an error.
fn with_severity(d: &Diagnostic, severity: &str) -> Value {
    let mut v = json!(d);
    v["severity"] = json!(severity);
    v
}

/// The call-level `check.preconditions_unchecked` note (info, V6 A20): the callers whose
/// call-site precondition checks could not run or were undecided, each with why.
fn preconditions_note(unchecked: &[UncheckedCaller]) -> Option<Value> {
    if unchecked.is_empty() {
        return None;
    }
    let d = Diagnostic::new("check.preconditions_unchecked", preconditions_text(unchecked))
        .hint("these calls were not checked against their callees' requires rows; keep their inputs within them by hand, or move the call into a function the solver can follow");
    Some(with_severity(&d, "info"))
}

/// The note's message: `could not check the calls to callees with requires in `shout` (uses
/// String in shout); …`.
fn preconditions_text(unchecked: &[UncheckedCaller]) -> String {
    let each: Vec<String> = unchecked
        .iter()
        .map(|u| format!("`{}` ({})", u.caller, u.reason))
        .collect();
    format!(
        "could not check the calls to callees with requires rows in {}",
        each.join("; ")
    )
}

/// What a `check` call runs: its validated parameters.
enum CheckJob {
    Props {
        scope: Scope,
        cfg: CheckConfig,
    },
    /// `check` with `adequacy: true`: mutates the implementation in a rolled-back scratch copy.
    Adequacy {
        name: String,
        target: Option<String>,
        cfg: AdequacyConfig,
    },
}

/// `p` as the check to run, with its budget from `st`.
fn check_job(st: &State, p: CheckParams) -> Result<CheckJob, Vec<Diagnostic>> {
    if p.adequacy == Some(true) {
        // Adequacy runs its own sampled checks of each mutant; enumeration does not apply.
        if p.exhaustive == Some(true) {
            return Err(one(Diagnostic::new(
                "mcp.bad_params",
                "`exhaustive` does not apply to `adequacy`",
            )));
        }
        if p.prove == Some(true) {
            return Err(one(Diagnostic::new(
                "mcp.bad_params",
                "`prove` does not apply to `adequacy`",
            )));
        }
        let Some(name) = p.name else {
            return Err(one(Diagnostic::new(
                "mcp.bad_params",
                "`adequacy` needs `name`",
            )));
        };
        let mut cfg = AdequacyConfig::default();
        cfg.time = st.check_budget(cfg.time);
        if let Some(n) = p.trials {
            cfg.check.trials = n.clamp(1, 100_000);
        }
        return Ok(CheckJob::Adequacy {
            name,
            target: p.target,
            cfg,
        });
    }
    if p.target.is_some() {
        return Err(one(Diagnostic::new(
            "mcp.bad_params",
            "`target` only applies with `adequacy: true`",
        )));
    }
    let mut cfg = CheckConfig {
        time: st.check_budget(Duration::from_secs(30)),
        ..CheckConfig::default()
    };
    if let Some(n) = p.trials {
        cfg.trials = n.clamp(1, 100_000);
    }
    cfg.exhaustive = p.exhaustive.unwrap_or(false);
    // `prove` does not change the call's budget (A24).
    if p.prove == Some(true) {
        cfg.prove = Some(st.prove.clone().unwrap_or_default());
    }
    cfg.seed = match p.seed {
        None => Seed::Derived,
        Some(SeedParam::Int(n)) => Seed::Fixed(n),
        Some(SeedParam::Text(s)) if s == "random" => Seed::Random,
        Some(SeedParam::Text(s)) => Seed::Fixed(s.parse().map_err(|_| {
            one(Diagnostic::new(
                "mcp.bad_params",
                format!("`seed` must be an integer or \"random\", not `{s}`"),
            ))
        })?),
    };
    let scope = match p.name {
        Some(n) => Scope::Named(n),
        None => Scope::All,
    };
    Ok(CheckJob::Props { scope, cfg })
}

impl CheckJob {
    /// The job with `halt` ending it early, as if its time ran out.
    fn with_halt(mut self, halt: &Halt) -> CheckJob {
        match &mut self {
            CheckJob::Props { cfg, .. } => cfg.trial.halt = Some(halt.clone()),
            CheckJob::Adequacy { cfg, .. } => cfg.check.trial.halt = Some(halt.clone()),
        }
        self
    }

    /// Runs the check on `cb`, writing its results to `cb`'s cache. With the reply, what it says
    /// if the check was halted: `None` when the halt cut nothing short (it came after the check
    /// had done all it would). A bounded exhaustive pass does not count as cut: the deadline
    /// ends deepening the same way. A proof attempt the halt cut short counts.
    fn run(&self, cb: &mut Codebase) -> (Reply, Option<&'static str>) {
        match self {
            CheckJob::Props { scope, cfg } => {
                let report = match alang_check::check_report(cb, scope, cfg) {
                    Ok(r) => r,
                    Err(d) => return (Err(one(d)), None),
                };
                let rs = report.results;
                // An unchecked result without a fault is one the deadline or the halt cut short.
                let cut = if rs
                    .iter()
                    .any(|r| r.status == Status::Unchecked && r.fault.is_none())
                {
                    Some(
                        "the check was cancelled; the properties it finished are reported and cached",
                    )
                } else if rs
                    .iter()
                    .any(|r| r.proof.as_ref().is_some_and(Proof::is_cancelled))
                {
                    Some(
                        "the check was cancelled while proving; its results are reported and \
                         cached, but the proofs it cut short are not",
                    )
                } else {
                    None
                };
                let named = |keep: &dyn Fn(Status) -> bool| {
                    rs.iter()
                        .filter(|r| keep(r.status))
                        .map(|r| r.property.clone())
                        .collect::<Vec<_>>()
                };
                let mut out = json!({
                    "checks": checks_json(&rs),
                    "summary": {
                        "passed": rs.iter().filter(|r| r.status == Status::Passed).count(),
                        "failed": named(&|s| matches!(s, Status::Failed | Status::BudgetExceeded | Status::TypeMismatch | Status::Effectful)),
                        "unchecked": named(&|s| s == Status::Unchecked),
                        "unimplemented": named(&|s| s == Status::Unimplemented),
                        "drifted": rs.iter().filter(|r| r.drifted).map(|r| r.property.clone()).collect::<Vec<_>>(),
                    },
                });
                let notes: Vec<Value> = no_solver_note(&rs)
                    .into_iter()
                    .chain(preconditions_note(&report.unchecked_callers))
                    .collect();
                if !notes.is_empty() {
                    out["notes"] = json!(notes);
                }
                (Ok(out), cut)
            }
            CheckJob::Adequacy { name, target, cfg } => {
                let a = match alang_check::adequacy::adequacy(cb, name, target.as_deref(), cfg) {
                    Ok(a) => a,
                    Err(d) => return (Err(one(d)), None),
                };
                let cut = (a.unrun > 0).then_some(
                    "the check was cancelled; the mutants it ran are scored, the rest are unrun",
                );
                let mut out = json!({
                    "name": a.name, "subject": a.subject,
                    "score": { "killed": a.killed, "run": a.run },
                    "survived": a.survived, "unrun": a.unrun,
                    "dropped": a.dropped, "capped": a.capped,
                });
                // Only when some were dropped so. Mutants that did not apply are the normal
                // case (they do not type-check), so that count has no hint; stuck_in_todo's is
                // the CLI's `note adequacy.stuck_in_todo:` line.
                use alang_check::adequacy::{
                    NO_MUTANTS_RAN, STUCK_IN_TODO, STUCK_IN_TODO_HINT, no_mutants_ran,
                };
                if a.unapplied > 0 {
                    out["unapplied"] = json!(a.unapplied);
                }
                if a.stuck_in_todo > 0 {
                    out["stuck_in_todo"] = json!({ "code": STUCK_IN_TODO, "count": a.stuck_in_todo, "hint": STUCK_IN_TODO_HINT });
                }
                // Coded like the CLI's `warning adequacy.no_mutants_ran:` line.
                if let Some(w) = no_mutants_ran(&a) {
                    out["warning"] = json!({ "code": NO_MUTANTS_RAN, "message": w });
                }
                (Ok(json!({ "adequacy": out })), cut)
            }
        }
    }
}

/// Runs `check` in the pool, on a snapshot of the codebase as of this request (C5b, plan A6),
/// holding one slot for the whole check; what it cached is merged back on the worker
/// ([`alang_check::absorb`]), keeping the stronger evidence where another check wrote the same
/// row meanwhile. The reply describes the codebase as of the request's arrival: it has
/// `"stale": true` when the codebase changed meanwhile, and `notes` (`internal` diagnostics)
/// when the merge found a counterexample contradicting a concurrent pass (an error reply gets
/// those notes appended); `notes` also has an info `check.no_solver` when `prove` found no
/// solver. Proofs recorded or forgotten on the snapshot merge back too.
///
/// `halt` cancels a queued check (`check.cancelled`) and ends a running one early, as if its
/// time ran out: what it finished is reported and merged as usual, and an `Ok` reply gets
/// `cancelled` when the halt cut something short.
///
/// Known costs: the snapshot (SQLite's backup) is taken here, on the worker, in time
/// proportional to the image's size; and each queued check holds its in-memory copy of the
/// image until it gets a slot. There is deliberately no cache-only fast path.
pub fn check(st: &mut State, p: CheckParams, halt: &Halt) -> Answer {
    if let Err(d) = st.pool.admit() {
        return Answer::Now(Err(one(d)));
    }
    let job = match check_job(st, p) {
        Ok(j) => j.with_halt(halt),
        Err(ds) => return Answer::Now(Err(ds)),
    };
    let mut snap = match st.cb.snapshot() {
        Ok(s) => s,
        Err(d) => return Answer::Now(Err(one(d))),
    };
    let at = st.generation;
    let (slots, halt) = (st.pool.slots().clone(), halt.clone());
    Answer::Later(Box::new(move || {
        let Some(_slot) = slots.acquire(&halt) else {
            return Done::Reply(Err(one(Diagnostic::new(
                "check.cancelled",
                "the check was cancelled before it started",
            ))));
        };
        let before = match snap.cache_rows() {
            Ok(r) => r,
            Err(d) => return Done::Reply(Err(one(d))),
        };
        let (mut reply, cut) = job.run(&mut snap);
        // rmcp drops a cancelled request's reply, but the log keeps it.
        if halt.is_requested()
            && let Ok(out) = &mut reply
            && let Some(message) = cut
        {
            out["cancelled"] = json!({ "code": "check.cancelled", "message": message });
        }
        let delta = match snap.cache_rows() {
            Ok(r) => r.since(&before),
            Err(d) => return Done::Reply(Err(one(d))),
        };
        if reply.is_err() && delta.is_empty() {
            return Done::Reply(reply);
        }
        // An `Ok` reply with nothing to merge still goes back to the worker, only to compute
        // `stale` (the generation lives there): do not turn it into a `Done::Reply`. The merge
        // does not call `st.changed()`: cache rows touch neither the expansion cache nor debug
        // sessions.
        Done::OnWorker(Box::new(move |st| {
            let notes = alang_check::absorb(&mut st.cb, &delta).map_err(one)?;
            let mut out = match reply {
                Ok(out) => out,
                Err(mut ds) => {
                    ds.extend(notes);
                    return Err(ds);
                }
            };
            if st.generation != at {
                out["stale"] = json!(true);
            }
            if !notes.is_empty() {
                let mut all = out["notes"].as_array().cloned().unwrap_or_default();
                all.extend(notes.iter().map(|n| json!(n)));
                out["notes"] = json!(all);
            }
            Ok(out)
        }))
    }))
}

/// The largest `max_steps` a run (an eval or a debug session) may ask for.
pub const MAX_STEPS: u64 = 1_000_000_000;
/// The largest `timeout_ms` a run may ask for (for a debug session, running time: paused time
/// does not count).
pub const MAX_TIMEOUT_MS: u64 = 60_000;

/// `config` with a run's requested limits, clamped to `1..=MAX_STEPS` and
/// `1..=MAX_TIMEOUT_MS`. Steps not asked for are `MAX_STEPS` (D-1: the time limit binds
/// first); time not asked for is eval's default.
pub(crate) fn limits(
    max_steps: Option<u64>,
    timeout_ms: Option<u64>,
    mut config: Config,
) -> Config {
    let d = Config::default();
    config.max_steps = max_steps.unwrap_or(MAX_STEPS).clamp(1, MAX_STEPS);
    let ms = timeout_ms
        .unwrap_or(d.timeout.as_millis() as u64)
        .clamp(1, MAX_TIMEOUT_MS);
    config.timeout = Duration::from_millis(ms);
    config
}

/// A run's seed, if one was given: an integer, as a number or a string of digits.
pub(crate) fn run_seed(p: &Option<SeedParam>) -> Result<Option<u64>, Vec<Diagnostic>> {
    match p {
        None => Ok(None),
        Some(SeedParam::Int(n)) => Ok(Some(*n)),
        Some(SeedParam::Text(s)) => s.parse().map(Some).map_err(|_| {
            one(Diagnostic::new(
                "mcp.bad_params",
                format!("`seed` must be a non-negative integer, not `{s}`"),
            )
            .hint("pass a number, or a string of digits for one above 2^53"))
        }),
    }
}

/// Prepares `eval` here, on the worker, and hands its run to the pool (C5 plan A1, A2): the
/// prepared program is the snapshot of the codebase as of this request. A fault is located back
/// on the worker (B6).
pub fn eval(st: &mut State, p: EvalParams, halt: &Halt) -> Answer {
    if let Err(d) = st.pool.admit() {
        return Answer::Now(Err(one(d)));
    }
    let (prepared, seed) = match prepare(st, &p, halt) {
        Ok(x) => x,
        Err(ds) => return Answer::Now(Err(ds)),
    };
    let stale = match st.cb.stale_reached(prepared.def()) {
        Ok(s) => stale_notes(&s, "ran"),
        Err(d) => return Answer::Now(Err(one(d))),
    };
    let capped = Capped::of(&p);
    let (slots, halt) = (st.pool.slots().clone(), halt.clone());
    Answer::Later(Box::new(move || {
        let Some(_slot) = slots.acquire(&halt) else {
            return Done::Reply(Err(one(Diagnostic::new(
                "eval.cancelled",
                "evaluation was cancelled before it started",
            ))));
        };
        match prepared.run(None) {
            Ok(mut e) => {
                e.notes.extend(stale);
                Done::Reply(Ok(eval_json(&e, seed)))
            }
            Err(failed) => Done::OnWorker(Box::new(move |st| {
                let mut ds = capped.note(failed.locate(&st.cb));
                ds.extend(stale);
                Err(ds)
            })),
        }
    }))
}

/// Which of an eval's requested limits were clamped to their caps (C5 B7).
#[derive(Clone, Copy, Default)]
struct Capped {
    steps: bool,
    time: bool,
}

impl Capped {
    fn of(p: &EvalParams) -> Capped {
        Capped {
            steps: p.max_steps.is_some_and(|n| n > MAX_STEPS),
            time: p.timeout_ms.is_some_and(|n| n > MAX_TIMEOUT_MS),
        }
    }

    /// `ds`, with a note on the cap leading the hint of a budget or timeout fault whose limit
    /// was clamped: the agent asked for more than it got. Any hint already there (a backtrace,
    /// the output before the fault) follows, so the output stays last.
    fn note(self, mut ds: Vec<Diagnostic>) -> Vec<Diagnostic> {
        for d in &mut ds {
            let note = match d.code.as_str() {
                "eval.budget_exceeded" if self.steps => format!("max_steps is at most {MAX_STEPS}"),
                "eval.timeout" if self.time => format!("timeout_ms is at most {MAX_TIMEOUT_MS}"),
                _ => continue,
            };
            d.hint = Some(match d.hint.take() {
                Some(h) => format!("{note}\n\n{h}"),
                None => note,
            });
        }
        ds
    }
}

/// `eval`'s config, from its parameters and `halt`, and its prepared program; and the seed, if
/// one was given (it is echoed).
fn prepare(
    st: &mut State,
    p: &EvalParams,
    halt: &Halt,
) -> Result<(Prepared, Option<u64>), Vec<Diagnostic>> {
    bounded("expr", &p.expr)?;
    let mut config = limits(p.max_steps, p.timeout_ms, Config::default());
    let seed = run_seed(&p.seed)?;
    if let Some(s) = seed {
        config.seed = s;
    }
    config.real_clock = p.clock == Some(ClockParam::Real);
    config.halt = Some(halt.clone());
    config.net = net_policy(st.allow_net);
    config.fs = st.fs.clone();
    let flag = Arc::new(AtomicBool::new(false));
    config.env_read = Some(flag.clone());
    st.redact = Some(flag);
    let prepared = prepare_eval(&st.cb, &p.expr, &config, &mut st.cache)?;
    Ok((prepared, seed))
}

/// The most bytes of a printed value an `eval` reply holds, as for captured output (R4).
pub const MAX_VALUE: usize = 1 << 20;

/// `v`, or its first `MAX_VALUE` bytes (to a char boundary) and a marker with its full length.
fn bounded_value(v: &str) -> String {
    if v.len() <= MAX_VALUE {
        return v.to_string();
    }
    let mut kept = MAX_VALUE;
    while !v.is_char_boundary(kept) {
        kept -= 1;
    }
    format!(
        "{}\n…[value truncated: {} more bytes, {} bytes in all]",
        &v[..kept],
        v.len() - kept,
        v.len()
    )
}

/// The network policy of MCP `eval` and debug runs (N4 plan A3): loopback only unless the
/// server runs with `--allow-net`.
pub(crate) fn net_policy(allow_net: bool) -> NetPolicy {
    if allow_net {
        NetPolicy::Open
    } else {
        NetPolicy::Loopback
    }
}

/// The file policy of MCP `eval` and debug runs (F1 spec §7): confined to the image's
/// directory unless the server runs with `--allow-fs`, which lifts only the confinement: the
/// codebase's own files stay protected (decision Q-3 (a)). If the sandbox can't be built (the
/// directory vanished), everything is refused.
pub(crate) fn fs_policy(allow_fs: bool, codebase: &Path, dir: &Path) -> FsPolicy {
    // A bare file name (`code.db`) has an empty parent: the image is in the process cwd.
    let dir = if dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        dir
    };
    let protected = protected_files(codebase);
    if allow_fs {
        return FsPolicy::Confined(Arc::new(Sandbox::protect_only(dir, &protected)));
    }
    let cwd = std::env::current_dir().unwrap_or_else(|_| dir.to_path_buf());
    match Sandbox::new(dir, &cwd, &protected) {
        Ok(s) => FsPolicy::Confined(Arc::new(s)),
        Err(_) => FsPolicy::Confined(Arc::new(Sandbox::refuse_all(dir))),
    }
}

fn eval_json(e: &Evaluated, seed: Option<u64>) -> Value {
    let mut out = json!({ "type": e.type_text, "stdout": e.stdout });
    if !e.stderr.is_empty() {
        out["stderr"] = json!(e.stderr);
    }
    match &e.outcome {
        EvalOutcome::Value(v) => out["value"] = json!(bounded_value(v)),
        EvalOutcome::Exited(n) => out["exit_code"] = json!(n),
    }
    if let Some(s) = seed {
        out["seed"] = json!(s.to_string());
    }
    if !e.notes.is_empty() {
        out["notes"] = json!(e.notes);
    }
    out
}

/// The most `eval.stale` notes one reply carries; the rest are counted in one more.
const MAX_STALE_NOTES: usize = 20;

/// One `eval.stale` note per todo name an expression reaches, sorted, at most
/// `MAX_STALE_NOTES` and then one counting the rest (A1 T7, H-2). `verb` is "ran" or "typed".
pub fn stale_notes(stale: &[Stale], verb: &str) -> Vec<Diagnostic> {
    let hint = "see `todo`; `update` it to the current code";
    let mut out: Vec<Diagnostic> = stale
        .iter()
        .take(MAX_STALE_NOTES)
        .map(|s| {
            Diagnostic::new(
                "eval.stale",
                format!(
                    "`{}` is in todo ({}): this {verb} its version from before that change",
                    s.name, s.reason
                ),
            )
            .hint(hint)
        })
        .collect();
    if stale.len() > MAX_STALE_NOTES {
        out.push(
            Diagnostic::new(
                "eval.stale",
                match stale.len() - MAX_STALE_NOTES {
                    1 => "1 more name in todo is reached".to_string(),
                    n => format!("{n} more names in todo are reached"),
                },
            )
            .hint(hint),
        );
    }
    out
}

/// What `typeof` found: the type, and the stale-code notes.
pub struct Typed {
    pub ty: String,
    pub notes: Vec<Diagnostic>,
}

/// The type of `p.expr`, as surface text: as eval checks it (`check_edge_expr`).
pub fn type_of_report(st: &mut State, p: TypeofParams) -> Result<Typed, Vec<Diagnostic>> {
    bounded("expr", &p.expr)?;
    let (d, e) = parse_eval(&p.expr).map_err(one)?;
    let cx = st.cb.eval_context().map_err(one)?;
    let e = cx.resolve_expr(&d, &e)?;
    // The type eval runs: an expression leaving only std's Fs is typed inside with-real-fs.
    let checked = cx.check_edge_expr(&e)?;
    let def = cx.convert(&checked).map_err(one)?;
    let notes = stale_notes(&st.cb.stale_reached(&def).map_err(one)?, "typed");
    Ok(Typed {
        ty: type_text(&checked.scheme.to_surface()),
        notes,
    })
}

/// The `typeof` tool's reply: `{"type": …}`, and `notes` when it reached todo code.
pub fn type_of_json(t: &Typed) -> Value {
    let mut out = json!({ "type": t.ty });
    if !t.notes.is_empty() {
        out["notes"] = json!(t.notes);
    }
    out
}

/// The `typeof` tool: `type_of_report` rendered by `type_of_json`.
pub fn type_of(st: &mut State, p: TypeofParams) -> Reply {
    Ok(type_of_json(&type_of_report(st, p)?))
}

/// A term's spec as `view` shows it.
#[derive(Debug, Clone)]
pub struct SpecPart {
    /// The spec as `spec_source` shows it.
    pub source: String,
    /// The cached results of the spec's properties.
    pub checks: Vec<CheckResult>,
    /// (property name, its lock) for every row of the spec, requires rows (V6) included,
    /// sorted by name; unlocked rows are left out.
    pub locks: Vec<(String, alang_store::LockView)>,
}

/// What `view` shows about a name.
#[derive(Debug, Clone)]
pub struct ViewReport {
    pub view: alang_store::Viewed,
    /// For a term with a spec.
    pub spec: Option<SpecPart>,
    /// For a law: its cached results.
    pub law_checks: Option<Vec<CheckResult>>,
    /// For a locked lockable item.
    pub lock: Option<alang_store::LockView>,
    /// For a splice definition: what it expands to, or the first reason it could not expand.
    pub expanded: Option<Result<String, Diagnostic>>,
    /// For an effect (V8): its laws, `(short name, source)`, in name order.
    pub laws: Vec<(String, String)>,
    /// For an effect, the conformance rows checking its laws; for a handler, the rows it
    /// conforms by: in row-name order.
    pub conformances: Vec<ConformanceView>,
}

/// A conformance row (`H/L`, V8 §3) as `view` shows it.
#[derive(Debug, Clone)]
pub struct ConformanceView {
    pub handler: String,
    pub effect: String,
    pub law: String,
    /// Its cached status text, as `ls` shows it (`unchecked` when there is none).
    pub status: String,
}

/// The conformance rows whose handler or effect is `name`, with their cached status.
fn conformance_views(cb: &Codebase, name: &str) -> Result<Vec<ConformanceView>, Diagnostic> {
    let rows: Vec<_> = cb
        .conformances()?
        .into_iter()
        .filter(|(_, c)| c.handler == name || c.effect == name)
        .collect();
    if rows.is_empty() {
        return Ok(Vec::new());
    }
    // A handler's or an effect's name selects its conformance rows too.
    let mine = alang_check::cached(cb, name)?;
    let views = rows
        .into_iter()
        .map(|(row, c)| ConformanceView {
            status: mine.iter().find(|r| r.property == row).map_or_else(
                || Status::Unchecked.as_str().to_string(),
                |r| r.status_text(),
            ),
            law: c.law.unwrap_or_default(),
            handler: c.handler,
            effect: c.effect,
        })
        .collect();
    Ok(views)
}

/// Views `p.name`: its source, and its spec, checks, lock and expansion where it has them.
pub fn view_report(st: &mut State, p: NameParams) -> Result<ViewReport, Vec<Diagnostic>> {
    let v = st.cb.view(&p.name).map_err(one)?;
    let conformances = if matches!(v.item.kind, Kind::Effect | Kind::Term) {
        conformance_views(&st.cb, &v.item.name).map_err(one)?
    } else {
        Vec::new()
    };
    let mut spec = None;
    let mut law_checks = None;
    if v.item.kind == Kind::Term
        && let Some(source) = &v.spec
    {
        let mut checks = alang_check::cached(&st.cb, &v.item.name).map_err(one)?;
        // A handler's conformance rows are shown apart (`conforms`), not in its spec.
        checks.retain(|r| {
            !conformances
                .iter()
                .any(|c| r.property == format!("{}/{}", c.handler, c.law))
        });
        let mut locks = Vec::new();
        // Every row of the spec, requires rows (V6) included.
        let t = v.item.name.as_str();
        let (mut rows, props) = st.cb.spec_rows(t).map_err(one)?;
        rows.extend(props);
        rows.sort_by(|a, b| a.name.cmp(&b.name));
        for p in rows {
            if let Some(l) = st.cb.lock_view(p.kind, &p.name).map_err(one)? {
                locks.push((p.name, l));
            }
        }
        spec = Some(SpecPart {
            source: source.clone(),
            checks,
            locks,
        });
    } else if v.item.kind == Kind::Law
        // An effect law never runs on its own (V8 §3): it has no checks, only its conformances.
        && !st.cb.effect_law_names().map_err(one)?.contains(&v.item.name)
    {
        law_checks = Some(alang_check::cached(&st.cb, &v.item.name).map_err(one)?);
    }
    let mut lock = None;
    if v.item.kind.is_lockable() {
        lock = st.cb.lock_view(v.item.kind, &v.item.name).map_err(one)?;
    }
    let mut expanded = None;
    if v.item.kind == Kind::Term {
        let key = (v.item.hash, v.item.idx);
        let group = st.cb.term_group(&key.0).map_err(one)?;
        if group
            .get(key.1 as usize)
            .is_some_and(|d| matches!(d.body, HCore::Splice(_)))
        {
            expanded = match expansion(&st.cb, key, &Config::default(), &mut st.cache) {
                Ok(src) => Some(Ok(src)),
                Err(ds) => ds.into_iter().next().map(Err),
            };
        }
    }
    let mut laws = Vec::new();
    if v.item.kind == Kind::Effect {
        let prefix = format!("{}/", v.item.name);
        for row in st.cb.effect_laws(&v.item.name).map_err(one)? {
            let source = st.cb.view(&row).map_err(one)?.source;
            let short = row.strip_prefix(&prefix).unwrap_or(&row).to_string();
            laws.push((short, source));
        }
    }
    Ok(ViewReport {
        view: v,
        spec,
        law_checks,
        lock,
        expanded,
        laws,
        conformances,
    })
}

/// The `view` tool's reply for a report.
pub fn view_json(r: &ViewReport) -> Value {
    let v = &r.view;
    let mut out = json!({ "item": item_json(&v.item), "source": v.source });
    if let Some(spec) = &r.spec {
        out["spec"] = json!({ "source": spec.source, "checks": checks_json(&spec.checks) });
        let locks: Vec<Value> = spec
            .locks
            .iter()
            .map(|(name, l)| {
                let mut j = lock_json(l);
                j["property"] = json!(name);
                j
            })
            .collect();
        out["spec"]["locks"] = json!(locks);
    }
    if let Some(checks) = &r.law_checks {
        out["checks"] = checks_json(checks);
    }
    if v.item.kind == Kind::Effect && !r.laws.is_empty() {
        let laws: Vec<Value> = r
            .laws
            .iter()
            .map(|(name, source)| json!({ "name": name, "source": source }))
            .collect();
        out["laws"] = json!(laws);
        let rows: Vec<Value> = r
            .conformances
            .iter()
            .map(|c| json!({ "handler": c.handler, "law": c.law, "status": c.status }))
            .collect();
        out["conformances"] = json!(rows);
    } else if v.item.kind == Kind::Term && !r.conformances.is_empty() {
        let rows: Vec<Value> = r
            .conformances
            .iter()
            .map(|c| json!({ "effect": c.effect, "law": c.law, "status": c.status }))
            .collect();
        out["conforms"] = json!(rows);
    }
    if let Some(l) = &r.lock {
        out["lock"] = lock_json(l);
    }
    match &r.expanded {
        Some(Ok(src)) => out["expanded"] = json!(src),
        Some(Err(d)) => out["expanded_error"] = json!({ "code": d.code, "message": d.message }),
        None => {}
    }
    if let Some(s) = v.notes {
        out["notes"] = json!(s.marker());
    }
    if !v.holes.is_empty() {
        out["holes"] = holes_json(&v.holes);
    }
    out
}

/// The `view` tool: `view_report` rendered by `view_json`.
pub fn view(st: &mut State, p: NameParams) -> Reply {
    Ok(view_json(&view_report(st, p)?))
}

pub fn dependents(st: &mut State, p: NameParams) -> Reply {
    Ok(items_json(&st.cb.dependents(&p.name).map_err(one)?))
}

pub fn dependencies(st: &mut State, p: NameParams) -> Reply {
    Ok(items_json(&st.cb.dependencies(&p.name).map_err(one)?))
}

/// The most entries each `context` list holds (W1a §2); the rest are counted in `more`.
pub const CONTEXT_CAP: usize = 50;

/// What `context` shows (W1a §2): the store's `NameContext`, and the cached results of the
/// properties about the name: a definition's spec rows, or a spec row or law itself.
#[derive(Debug, Clone)]
pub struct ContextReport {
    pub context: alang_store::NameContext,
    pub checks: Vec<CheckResult>,
}

/// Whether `context` shows a `specs` part for `c`: a current definition, spec row or law.
pub fn shows_specs(c: &alang_store::NameContext) -> bool {
    c.current && matches!(c.item.kind, Kind::Term | Kind::Spec | Kind::Law)
}

/// A spec's (or a law's) status from its properties' cached results: `none` without any,
/// `failing` if one failed (as `check`'s summary counts failures), `unchecked` if one has no
/// verdict (`Unchecked`, or `Unimplemented`: a spec row whose definition is not there yet),
/// else `checked`.
pub fn spec_status(rs: &[CheckResult]) -> &'static str {
    let failing = |s| {
        matches!(
            s,
            Status::Failed | Status::BudgetExceeded | Status::TypeMismatch | Status::Effectful
        )
    };
    if rs.is_empty() {
        "none"
    } else if rs.iter().any(|r| failing(r.status)) {
        "failing"
    } else if rs
        .iter()
        .any(|r| matches!(r.status, Status::Unchecked | Status::Unimplemented))
    {
        "unchecked"
    } else {
        "checked"
    }
}

/// `context`'s report for `p.name`. Read-only: it reads cached results and runs, expands and
/// remembers nothing, so the generation, the expansion cache and `failed_defines` stay as
/// they were.
pub fn context_report(st: &mut State, p: NameParams) -> Result<ContextReport, Vec<Diagnostic>> {
    let context = st.cb.name_context(&p.name).map_err(one)?;
    let name = context.item.name.as_str();
    let checks = if !shows_specs(&context) {
        Vec::new()
    } else if context.item.kind == Kind::Term {
        if context.spec_rows.is_empty() {
            Vec::new()
        } else {
            let mut rs = alang_check::cached(&st.cb, name).map_err(one)?;
            // Only the spec's rows: a handler's conformance rows are not its spec.
            rs.retain(|r| context.spec_rows.iter().any(|(n, _)| *n == r.property));
            rs
        }
    } else if context.item.kind == Kind::Law
        && st.cb.effect_law_names().map_err(one)?.contains(name)
    {
        // An effect law never runs on its own (V8 §3), as in `view`.
        Vec::new()
    } else {
        alang_check::cached(&st.cb, name).map_err(one)?
    };
    Ok(ContextReport { context, checks })
}

/// At most `CONTEXT_CAP` of `entries` as `{"items": [...]}`, with `"more": N` when N were left
/// out (W1a-A 1).
fn capped(entries: Vec<Value>) -> Value {
    let more = entries.len().saturating_sub(CONTEXT_CAP);
    let mut v = json!({ "items": entries.into_iter().take(CONTEXT_CAP).collect::<Vec<_>>() });
    if more > 0 {
        v["more"] = json!(more);
    }
    v
}

/// The `context` tool's reply for a report. A `(refines …)` law that names two definitions
/// is listed under `refines` in both their contexts, as it refers to both.
pub fn context_json(r: &ContextReport) -> Value {
    let c = &r.context;
    let mut out = item_json(&c.item);
    out["notes"] = json!(c.notes);
    out["holes"] = json!(c.holes);
    if let Some(t) = &c.todo {
        out["todo"] = json!(t);
    }
    out["dependencies"] = capped(c.dependencies.iter().map(item_json).collect());
    out["dependents"] = capped(
        c.dependents
            .iter()
            .map(|d| {
                let mut v = json!({ "kind": d.kind.as_str(), "name": d.name });
                if let Some(t) = &d.todo {
                    v["todo"] = json!(t);
                }
                v
            })
            .collect(),
    );
    if shows_specs(c) {
        let lock_of = |p: &str| {
            c.spec_rows
                .iter()
                .find(|(n, _)| n == p)
                .and_then(|(_, l)| *l)
        };
        let props = r
            .checks
            .iter()
            .map(|x| {
                let mut v = json!({ "name": x.property, "status": x.status.as_str() });
                if let Some(p) = &x.proof {
                    v["proof"] = json!(p.status.as_str());
                }
                if let Some(l) = lock_of(&x.property) {
                    v["lock"] = json!(l.as_str());
                }
                v
            })
            .collect();
        let names = |ns: &[String]| capped(ns.iter().map(|n| json!(n)).collect());
        let mut specs = json!({
            "status": spec_status(&r.checks),
            "properties": capped(props),
            "laws": names(&c.laws),
            "refines": names(&c.refines),
        });
        if let Some(a) = &c.assumption {
            specs["assume_total"] = json!({ "stale": a.stale });
            if let Some(l) = a.lock {
                specs["assume_total"]["lock"] = json!(l.as_str());
            }
        }
        out["specs"] = specs;
    }
    if let Some(l) = c.lock {
        out["lock"] = json!(l.as_str());
    }
    out
}

/// The `context` tool: `context_report` rendered by `context_json`.
pub fn context(st: &mut State, p: NameParams) -> Reply {
    Ok(context_json(&context_report(st, p)?))
}

/// A `kinds` value of `ls`/`find` (DX1 §4): an item kind, or `internal` for internal names.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize, Serialize, JsonSchema,
)]
#[serde(rename_all = "lowercase")]
#[schemars(crate = "rmcp::schemars")]
pub enum ListKind {
    Term,
    Data,
    Effect,
    Spec,
    Law,
    Assumption,
    Internal,
}

impl ListKind {
    fn of(k: Kind) -> ListKind {
        match k {
            Kind::Term => ListKind::Term,
            Kind::Data => ListKind::Data,
            Kind::Effect => ListKind::Effect,
            Kind::Spec => ListKind::Spec,
            Kind::Law => ListKind::Law,
            Kind::Assumption => ListKind::Assumption,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            ListKind::Term => "term",
            ListKind::Data => "data",
            ListKind::Effect => "effect",
            ListKind::Spec => "spec",
            ListKind::Law => "law",
            ListKind::Assumption => "assumption",
            ListKind::Internal => "internal",
        }
    }
}

/// What a default listing left out (DX1 §4): per class (spec, law, assumption, internal, in
/// `ListKind` order), and for `find` without `include_libs`, the matches in libraries.
///
/// `note()`/`line()` report the kinds count or else the library count, never both: both are
/// never non-zero together. `kinds` counts only rows under `lib.` that the listing showed, which
/// needs libraries visible (`include_libs`, implied by a `lib.` pattern, or a `namespace` under
/// `lib.`); `libs` (set only by `find`) counts the rows that listing hid because libraries were
/// not visible, so it is 0 whenever `kinds` can be non-zero.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Hidden {
    pub kinds: BTreeMap<ListKind, usize>,
    pub libs: usize,
}

impl Hidden {
    fn counts(&self) -> String {
        let parts: Vec<String> = self
            .kinds
            .iter()
            .map(|(k, n)| format!("{n} {}", k.as_str()))
            .collect();
        parts.join(", ")
    }

    /// The MCP `hidden` text (OPEN-12, OPEN-13), or `None` when nothing was left out.
    pub fn note(&self) -> Option<String> {
        if !self.kinds.is_empty() {
            let list: Vec<String> = self
                .kinds
                .keys()
                .map(|k| format!("\"{}\"", k.as_str()))
                .collect();
            Some(format!(
                "not listed: {}; kinds: [{}] lists them",
                self.counts(),
                list.join(", ")
            ))
        } else if self.libs > 0 {
            Some(format!(
                "not listed: {} in libraries; include_libs: true lists them",
                self.libs
            ))
        } else {
            None
        }
    }

    /// The CLI's last line for the same.
    pub fn line(&self) -> Option<String> {
        if !self.kinds.is_empty() {
            let list: Vec<&str> = self.kinds.keys().map(|k| k.as_str()).collect();
            Some(format!(
                "(not listed: {}; --kinds {} lists them)",
                self.counts(),
                list.join(",")
            ))
        } else if self.libs > 0 {
            Some(format!(
                "(not listed: {} in libraries; --include-libs lists them)",
                self.libs
            ))
        } else {
            None
        }
    }
}

/// Refuses `kinds: []`, which would list nothing (`mcp.bad_params`).
fn no_empty_kinds(kinds: Option<&[ListKind]>) -> Result<(), Vec<Diagnostic>> {
    match kinds {
        Some([]) => Err(one(Diagnostic::new(
            "mcp.bad_params",
            "`kinds` is empty: name at least one of term, data, effect, spec, law, assumption, \
             internal, or omit it",
        ))),
        _ => Ok(()),
    }
}

/// The name `i` is judged by: a spec row's (or a law row's) `target` in `target/prop`, split at
/// the last `/` as the store does (`spec_target`); any other item's own name, `/` and all.
fn row_target(i: &Item) -> &str {
    match i.kind {
        Kind::Spec | Kind::Law => i.name.rsplit_once('/').map_or(&i.name, |(t, _)| t),
        _ => &i.name,
    }
}

/// `items` (listed with `internal: true`) as `kinds` asks, and what a default listing hid
/// (DX1 §4, OPEN-10/11): by default an item under `lib.` shows only as a term, data type or
/// effect, and not as an internal name; the user's items keep the old rule (an internal name
/// only inside its owner's namespace `ns`).
fn lean(items: Vec<Item>, kinds: Option<&[ListKind]>, ns: &str) -> (Vec<Item>, Hidden) {
    let mut hidden = Hidden::default();
    let mut out = Vec::new();
    for i in items {
        let k = ListKind::of(i.kind);
        // A spec row `target/prop` is judged by its target.
        let target = row_target(&i);
        let in_lib = target.starts_with("lib.");
        let internal = alang_syntax::owner(target).is_some();
        let user_visible = !internal || alang_syntax::visible(target, ns);
        let keep = match kinds {
            Some(ks) => {
                // Only `internal` named: every item kind.
                let any_kind = ks.iter().all(|k| *k == ListKind::Internal);
                (any_kind || ks.contains(&k))
                    && (!internal || ks.contains(&ListKind::Internal) || (!in_lib && user_visible))
            }
            None if !in_lib => user_visible,
            None if matches!(k, ListKind::Spec | ListKind::Law | ListKind::Assumption) => {
                *hidden.kinds.entry(k).or_default() += 1;
                false
            }
            None if internal => {
                *hidden.kinds.entry(ListKind::Internal).or_default() += 1;
                false
            }
            None => true,
        };
        if keep {
            out.push(i);
        }
    }
    (out, hidden)
}

/// For `ls` over a broad scope (OPEN-14: `namespace`, else `prefix`, of at most 2 segments):
/// the items under `lib.` outside the scope's own namespace, counted per namespace instead.
fn summarise(items: Vec<Item>, scope: &str) -> (Vec<Item>, Vec<(String, usize)>) {
    let scope = scope.trim_end_matches('.');
    if scope.split('.').filter(|s| !s.is_empty()).count() > 2 {
        return (items, Vec::new());
    }
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut out = Vec::new();
    for i in items {
        let target = row_target(&i);
        let ns = alang_syntax::namespace_of(target);
        if target.starts_with("lib.") && ns != scope {
            *counts.entry(ns.to_string()).or_default() += 1;
        } else {
            out.push(i);
        }
    }
    (out, counts.into_iter().collect())
}

/// What `find` matched.
#[derive(Debug, Clone)]
pub struct FindReport {
    pub items: Vec<Item>,
    /// Items matched by name rather than by type; `find_json` marks them `"matched": "name"`.
    pub by_name: HashSet<(Kind, String)>,
    /// Builtins matched (DX1 §3), each with whether by name; none when `namespace` is given.
    pub builtins: Vec<(Builtin, bool)>,
    /// What the listing left out (DX1 §4): library specs, laws and internal names, or, without
    /// `include_libs`, the matches in libraries.
    pub hidden: Hidden,
}

/// A pattern with no whitespace or brackets (C6 spec §4).
fn bare_token(p: &str) -> bool {
    !p.is_empty() && !p.contains(|c: char| c.is_whitespace() || "()[]".contains(c))
}

/// Whether `d`, from a type search for a bare capitalised token, says the token is not a type:
/// it does not parse as one, names no type (`Intt`), or names one that needs arguments (`Pair`).
fn not_a_type(d: &Diagnostic) -> bool {
    d.code.starts_with("parse.")
        || d.code == "resolve.unknown_type"
        || d.code == "type.kind_mismatch"
}

/// Finds the items matching `p.pattern`, or with `p.docs` those whose notes do (C6 spec §4).
/// A bare token is a name search: every listed name containing it. If its last dotted segment
/// starts uppercase and it reads as a type, the type search runs too and its matches come first.
/// Any other pattern is a type search only. Items are then filtered as `kinds` asks (`lean`);
/// without `include_libs`, the matches in libraries are counted (OPEN-13).
pub fn find_report(st: &mut State, p: FindParams) -> Result<FindReport, Vec<Diagnostic>> {
    no_empty_kinds(p.kinds.as_deref())?;
    if p.docs {
        return Ok(FindReport {
            items: st.cb.find_notes(&p.pattern).map_err(one)?,
            by_name: HashSet::new(),
            builtins: Vec::new(),
            hidden: Hidden::default(),
        });
    }
    let pattern = p.pattern.trim();
    let l = Listing {
        prefix: String::new(),
        namespace: p.namespace,
        include_libs: p.include_libs,
        internal: true,
    }
    .implied(pattern);
    let ns = l.namespace.clone().unwrap_or_default();
    // Search libraries too, so that a search without them can say what they hold.
    let wide = Listing {
        include_libs: true,
        ..l.clone()
    };
    let (found, by_name, builtins) = find_matches(st, pattern, &wide)?;
    let (shown, libs): (Vec<Item>, Vec<Item>) =
        found.into_iter().partition(|i| l.shows(i.kind, &i.name));
    let (items, mut hidden) = lean(shown, p.kinds.as_deref(), &ns);
    hidden.libs = lean(libs, p.kinds.as_deref(), &ns).0.len();
    Ok(FindReport {
        items,
        by_name,
        builtins,
        hidden,
    })
}

/// `find_report`'s search over the names `l` shows: the items (type matches first), those of
/// them matched by name only, and the builtins matched.
#[allow(clippy::type_complexity)]
fn find_matches(
    st: &mut State,
    pattern: &str,
    l: &Listing,
) -> Result<(Vec<Item>, HashSet<(Kind, String)>, Vec<(Builtin, bool)>), Vec<Diagnostic>> {
    // Builtins live in no namespace.
    let with_builtins = l.namespace.is_none();
    let by_type = |(items, builtins): (Vec<Item>, Vec<Builtin>)| {
        let builtins = if with_builtins {
            builtins.into_iter().map(|b| (b, false)).collect()
        } else {
            Vec::new()
        };
        (items, builtins)
    };
    if !bare_token(pattern) {
        let (items, builtins) = by_type(st.cb.find_in(pattern, l)?);
        return Ok((items, HashSet::new(), builtins));
    }
    let last = pattern.rsplit('.').next().unwrap_or(pattern);
    // One view load answers both the type search and the builtins by name.
    let typed = last.starts_with(|c: char| c.is_ascii_uppercase());
    let bare = st.cb.find_bare_in(pattern, l, typed).map_err(one)?;
    let (mut items, mut builtins) = match bare.typed {
        Some(Ok(found)) => by_type(found),
        // Not a type after all: the name search alone answers.
        Some(Err(ds)) if ds.iter().all(not_a_type) => (Vec::new(), Vec::new()),
        Some(Err(ds)) => return Err(ds),
        None => (Vec::new(), Vec::new()),
    };
    if with_builtins {
        for b in bare.named {
            if !builtins.iter().any(|(t, _)| t.name == b.name) {
                builtins.push((b, true));
            }
        }
    }
    let by_type: HashSet<(Kind, String)> = items.iter().map(|i| (i.kind, i.name.clone())).collect();
    let mut by_name = HashSet::new();
    for i in st.cb.find_names(pattern, l).map_err(one)? {
        let key = (i.kind, i.name.clone());
        if !by_type.contains(&key) {
            by_name.insert(key);
            items.push(i);
        }
    }
    Ok((items, by_name, builtins))
}

/// The `find` tool's reply for a report: an item matched by name says `"matched": "name"`.
pub fn find_json(r: &FindReport) -> Value {
    let mut out = items_json(&r.items);
    for (v, i) in out["items"]
        .as_array_mut()
        .into_iter()
        .flatten()
        .zip(&r.items)
    {
        if r.by_name.contains(&(i.kind, i.name.clone())) {
            v["matched"] = json!("name");
        }
    }
    if !r.builtins.is_empty() {
        out["builtins"] = json!(
            r.builtins
                .iter()
                .map(|(b, by_name)| {
                    let mut v = json!({ "name": b.name, "type": b.type_text });
                    if *by_name {
                        v["matched"] = json!("name");
                    }
                    v
                })
                .collect::<Vec<_>>()
        );
    }
    if let Some(h) = r.hidden.note() {
        out["hidden"] = json!(h);
    }
    out
}

/// The `find` tool: `find_report` rendered by `find_json`.
pub fn find(st: &mut State, p: FindParams) -> Reply {
    Ok(find_json(&find_report(st, p)?))
}

/// What `ls` lists.
#[derive(Debug, Clone)]
pub struct LsReport {
    pub items: Vec<Item>,
    /// A spec property's or law's cached status text, or "precondition" for a requires row,
    /// keyed by (kind, name): only spec and law items have one, and a law may share a spec
    /// row's name.
    pub check: HashMap<(Kind, String), String>,
    /// Over a broad scope (OPEN-14), each library namespace's count of the items not listed
    /// one by one, sorted by name.
    pub namespaces: Vec<(String, usize)>,
    /// What the listing left out (DX1 §4): library specs, laws and internal names.
    pub hidden: Hidden,
}

/// Lists the items under `p.prefix`, with each property's cached status. Items are filtered as
/// `kinds` asks (`lean`), and a broad scope counts library namespaces instead (`summarise`).
pub fn ls_report(st: &mut State, p: LsParams) -> Result<LsReport, Vec<Diagnostic>> {
    no_empty_kinds(p.kinds.as_deref())?;
    let l = Listing {
        prefix: p.prefix.unwrap_or_default(),
        namespace: p.namespace,
        include_libs: p.include_libs,
        internal: true,
    }
    .implied("");
    let ns = l.namespace.clone().unwrap_or_default();
    let (items, hidden) = lean(st.cb.list(&l).map_err(one)?, p.kinds.as_deref(), &ns);
    let scope = l.namespace.as_deref().unwrap_or(&l.prefix);
    let (items, namespaces) = summarise(items, scope);
    let mut check = HashMap::new();
    // Properties show their cached status with its evidence, e.g. "passed (exhaustive ≤4)".
    // Listing never fails over it: if the results cannot be read, `check` is left out.
    if items
        .iter()
        .any(|i| matches!(i.kind, Kind::Spec | Kind::Law))
        && let Ok(results) = alang_check::cached_all(&st.cb)
    {
        let known: HashMap<String, String> = results
            .into_iter()
            .map(|r| (r.property.clone(), r.status_text()))
            .collect();
        for i in &items {
            if matches!(i.kind, Kind::Spec | Kind::Law)
                && let Some(s) = known.get(&i.name)
            {
                check.insert((i.kind, i.name.clone()), s.clone());
            }
        }
    }
    // An effect law never runs on its own (V8 §3): a conformance row runs it.
    if items.iter().any(|i| i.kind == Kind::Law)
        && let Ok(effect_laws) = st.cb.effect_law_names()
    {
        for i in &items {
            if i.kind == Kind::Law && effect_laws.contains(&i.name) {
                check.insert((i.kind, i.name.clone()), "effect law".to_string());
            }
        }
    }
    // A requires row is never run itself (V6 A16): its `check` says it is a precondition.
    if items.iter().any(|i| i.kind == Kind::Spec)
        && let Ok(preconditions) = st.cb.requires_names()
    {
        for i in &items {
            if i.kind == Kind::Spec && preconditions.contains(&i.name) {
                check.insert((i.kind, i.name.clone()), "precondition".to_string());
            }
        }
    }
    Ok(LsReport {
        items,
        check,
        namespaces,
        hidden,
    })
}

/// The `ls` tool's reply for a report.
pub fn ls_json(r: &LsReport) -> Value {
    let mut out = items_json(&r.items);
    for (v, i) in out["items"]
        .as_array_mut()
        .into_iter()
        .flatten()
        .zip(&r.items)
    {
        if let Some(s) = r.check.get(&(i.kind, i.name.clone())) {
            v["check"] = json!(s);
        }
    }
    if !r.namespaces.is_empty() {
        out["namespaces"] = json!(
            r.namespaces
                .iter()
                .map(|(n, c)| json!({ "name": n, "items": c }))
                .collect::<Vec<_>>()
        );
    }
    if let Some(h) = r.hidden.note() {
        out["hidden"] = json!(h);
    }
    out
}

/// The `ls` tool: `ls_report` rendered by `ls_json`.
pub fn ls(st: &mut State, p: LsParams) -> Reply {
    Ok(ls_json(&ls_report(st, p)?))
}

pub fn history(st: &mut State, p: HistoryParams) -> Reply {
    let entries = st.cb.history(&p.name).map_err(one)?;
    if entries.is_empty() {
        // Never bound and not a current name or hash: say so, with a suggestion.
        if let Err(d) = st.cb.view(&p.name)
            && d.code == "store.not_found"
        {
            return Err(one(d));
        }
    }
    Ok(json!({ "entries": entries.iter().map(log_json).collect::<Vec<_>>() }))
}

pub fn rename(st: &mut State, p: RenameParams) -> Reply {
    let kind = match p.kind.as_deref() {
        Some("term") => Kind::Term,
        Some("data") => Kind::Data,
        Some("effect") => Kind::Effect,
        Some(k @ ("spec" | "law" | "assumption")) => {
            return Err(one(Diagnostic::new("mcp.bad_params", format!("rename does not rename a {k}"))
                .hint("specs and assumptions move with the definition they name: rename the definition (kind term); laws move with rename_namespace")));
        }
        Some(k) => {
            return Err(one(Diagnostic::new(
                "mcp.bad_params",
                format!("unknown kind `{k}`"),
            )
            .hint(
                "kind is `term`, `data` or `effect`, or left out to take it from the name",
            )));
        }
        None => guessed_kind(st, &p.old),
    };
    st.cb.rename(kind, &p.old, &p.new)?;
    st.failed_defines.remove(&p.new);
    st.changed();
    Ok(json!({}))
}

/// The kind `rename` takes from a name without one given: see [`RenameParams::old`].
fn guessed_kind(st: &State, old: &str) -> Kind {
    if alang_syntax::is_ctor_name(old) {
        // An effect's name is capitalised too; the stored kind tells it from a data type.
        match st.cb.view(old) {
            Ok(v) if v.item.kind == Kind::Effect => Kind::Effect,
            _ => Kind::Data,
        }
    } else {
        Kind::Term
    }
}

pub fn rename_namespace(st: &mut State, p: RenameNamespaceParams) -> Reply {
    let moved = st.cb.rename_namespace(&p.old, &p.new)?;
    st.changed();
    Ok(json!({
        "moved": moved
            .iter()
            .map(|(k, o, n)| json!({"kind": k.as_str(), "old": o, "new": n}))
            .collect::<Vec<_>>(),
    }))
}

pub fn todo(st: &mut State, _p: TodoParams) -> Reply {
    let items = st.cb.todo().map_err(one)?;
    Ok(json!({ "items": items.iter().map(todo_json).collect::<Vec<_>>() }))
}

pub fn assumptions(st: &mut State, _p: AssumptionsParams) -> Reply {
    let rows = st.cb.assumptions().map_err(one)?;
    Ok(json!({
        "assumptions": rows
            .iter()
            .map(|a| json!({
                "name": a.name,
                "stale": a.stale,
                "lock": a.lock.map(|l| l.as_str()),
            }))
            .collect::<Vec<_>>(),
    }))
}

pub fn unassume(st: &mut State, p: UnassumeParams) -> Reply {
    let u = st.cb.unassume(&p.name)?;
    st.changed();
    Ok(json!({
        "moved": u.moved.iter().map(moved_json).collect::<Vec<_>>(),
        "todo": u.todo.iter().map(todo_json).collect::<Vec<_>>(),
    }))
}

pub fn notes(st: &mut State, p: NotesParams) -> Reply {
    let (name, ns) = st.cb.notes_named(&p.name).map_err(one)?;
    Ok(json!({ "name": name, "notes": ns.iter().map(note_json).collect::<Vec<_>>() }))
}

pub fn note_add(st: &mut State, p: NoteAddParams) -> Reply {
    bounded("text", &p.text)?;
    let id = st.cb.note_add(&p.name, &p.text).map_err(one)?;
    Ok(json!({ "id": id }))
}

pub fn note_edit(st: &mut State, p: NoteEditParams) -> Reply {
    bounded("text", &p.text)?;
    st.cb.note_edit(&p.name, p.id, &p.text).map_err(one)?;
    Ok(json!({}))
}

pub fn note_delete(st: &mut State, p: NoteDeleteParams) -> Reply {
    st.cb.note_delete(&p.name, p.id).map_err(one)?;
    Ok(json!({}))
}

fn lib_json(l: &Lib) -> Value {
    json!({
        "mount": l.mount,
        "name": l.name,
        "version": l.version,
        "state": l.state.to_string(),
        "source": l.source,
    })
}

pub fn lib_install(st: &mut State, p: LibInstallParams) -> Reply {
    let (b, source) = crate::stdlib::bundle_arg(&p.bundle, &st.dir)?;
    let i = st.cb.install_report(&b, p.mount.as_deref(), &source)?;
    st.changed();
    Ok(json!({
        "installed": i.rows.iter().map(lib_json).collect::<Vec<_>>(),
        "cleared": i.cleared.iter().map(named_json).collect::<Vec<_>>(),
        "todo": i.todo.iter().map(todo_json).collect::<Vec<_>>(),
    }))
}

pub fn lib_upgrade(st: &mut State, p: LibUpgradeParams) -> Reply {
    let (b, source) = crate::stdlib::bundle_arg(&p.bundle, &st.dir)?;
    let u = st.cb.upgrade(&p.mount, &b, &source, p.dry_run)?;
    if !p.dry_run {
        st.changed();
    }
    Ok(upgrade_json(&u))
}

pub fn lib_remove(st: &mut State, p: LibRemoveParams) -> Reply {
    let r = st.cb.remove_lib(&p.mount, p.force)?;
    st.changed();
    Ok(json!({
        "removed": r.names,
        "todo": r.todo.iter().map(todo_json).collect::<Vec<_>>(),
    }))
}

pub fn libs(st: &mut State, _p: TodoParams) -> Reply {
    let rows = st.cb.libs().map_err(one)?;
    Ok(json!({ "libs": rows.iter().map(lib_json).collect::<Vec<_>>() }))
}

/// `path`, made absolute and canonical as far as it exists: the whole path if it exists, else
/// its canonical parent joined with its file name.
fn canonical(path: &Path) -> PathBuf {
    if let Ok(c) = path.canonicalize() {
        return c;
    }
    let abs = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    match (abs.parent(), abs.file_name()) {
        (Some(dir), Some(name)) => dir
            .canonicalize()
            .map(|d| d.join(name))
            .unwrap_or_else(|_| abs.clone()),
        _ => abs,
    }
}

/// The files of the codebase at `codebase`, canonical: the image, its `-wal`, `-shm` and
/// `-journal` sidecars, and its interaction log (`<image>.interactions.jsonl`). Neither a build
/// nor an MCP eval or debug run may write them. If `codebase` is a symlink, the log is written
/// under the link's name, so that one is protected too.
pub(crate) fn protected_files(codebase: &Path) -> Vec<PathBuf> {
    let db = canonical(codebase);
    let mut protected = vec![db.clone()];
    for suffix in ["-wal", "-shm", "-journal"] {
        let mut s = db.clone().into_os_string();
        s.push(suffix);
        protected.push(PathBuf::from(s));
    }
    protected.push(crate::log::path(&db));
    let by_link = canonical(&crate::log::path(codebase));
    if !protected.contains(&by_link) {
        protected.push(by_link);
    }
    protected
}

/// The `build.bad_output` diagnostic: cannot write the executable to `output` because `why`.
fn bad_output(output: &Path, why: &str) -> Vec<Diagnostic> {
    one(Diagnostic::new(
        "build.bad_output",
        format!(
            "cannot write the executable to `{}`: {why}",
            output.display()
        ),
    )
    .hint("choose a new file name for the executable"))
}

/// Checks that `output` (as given, relative to the current directory) is somewhere a build may
/// write: not empty, not an existing directory, and not the codebase file at `codebase`, its
/// SQLite `-wal`, `-shm` or `-journal` files, or the image's interaction log
/// (`<image>.interactions.jsonl`) next to it. Fails with `build.bad_output`. MCP `build`
/// additionally applies the file policy (see `build`).
pub fn check_output(codebase: &Path, output: &Path) -> Result<(), Vec<Diagnostic>> {
    let bad = |why: &str| Err(bad_output(output, why));
    if output.as_os_str().is_empty() {
        return bad("the path is empty");
    }
    if output.is_dir() {
        return bad("it is a directory");
    }
    let out = canonical(output);
    if protected_files(codebase).contains(&out) {
        return bad("that file belongs to the codebase");
    }
    Ok(())
}

pub fn build(st: &mut State, p: BuildParams) -> Reply {
    if p.output.is_empty() {
        check_output(&st.path, Path::new(""))?;
    }
    let out = st.dir.join(&p.output);
    let out = std::path::absolute(&out).map_err(|e| {
        one(Diagnostic::new(
            "internal",
            format!("cannot resolve `{}`: {e}", out.display()),
        ))
    })?;
    check_output(&st.path, &out)?;
    if let FsPolicy::Confined(sb) = &st.fs {
        use alang_interp::sandbox::{Access, Verdict};
        // `out` is absolute and is the path build writes. The sandbox takes text, so a
        // non-UTF-8 path cannot be checked faithfully and is refused. Under `--allow-fs` the
        // sandbox only protects (export directories, hard links), as for eval writes.
        let Some(text) = out.to_str() else {
            return Err(bad_output(&out, "its path is not valid UTF-8"));
        };
        if let Err(v) = sb.resolve(text, Access::Write) {
            return Err(match v {
                Verdict::Outside => bad_output(&out, "it is outside the codebase's directory")
                    .into_iter()
                    .map(|d| {
                        d.hint("start the server with `alang serve --allow-fs` to build elsewhere")
                    })
                    .collect(),
                Verdict::Protected => bad_output(&out, "that file belongs to the codebase"),
                Verdict::NotFound => bad_output(&out, "its directory does not exist"),
                Verdict::Loop => bad_output(&out, "it goes through too many symbolic links"),
            });
        }
    }
    let built = alang_llvm::build_with(&st.cb, &p.main, &out, &mut st.cache)?;
    Ok(json!({ "binary": built.binary.to_string_lossy() }))
}

/// Every tool's name, in the order the server lists them.
pub const TOOLS: &[&str] = &[
    "define",
    "update",
    "fill",
    "patch",
    "eval",
    "typeof",
    "view",
    "dependents",
    "dependencies",
    "context",
    "find",
    "ls",
    "history",
    "rename",
    "rename_namespace",
    "todo",
    "check",
    "assumptions",
    "unassume",
    "debug_start",
    "debug_step",
    "debug_break",
    "debug_unbreak",
    "debug_breaks",
    "debug_frames",
    "debug_eval",
    "debug_watch",
    "debug_unwatch",
    "debug_snapshot",
    "debug_snapshots",
    "debug_rewind",
    "debug_drop",
    "debug_fork",
    "debug_redefine",
    "debug_end",
    "notes",
    "note_add",
    "note_edit",
    "note_delete",
    "build",
    "lib_install",
    "lib_upgrade",
    "lib_remove",
    "libs",
];

/// The keys whose string values are member references in tool results (A1 §2.7): an item's
/// `hash`, `update`'s and `history`'s `old`/`new`, a note's `at`.
const HASH_KEYS: &[&str] = &["hash", "old", "new", "at"];

/// `HASH` or `HASH:N` with a full 64-hex HASH: the hash and the `:N` suffix.
fn full_ref(s: &str) -> Option<(Hash, &str)> {
    let (hex, rest) = s.split_at_checked(64)?;
    let index = |n: &str| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit());
    if !(rest.is_empty() || rest.strip_prefix(':').is_some_and(index)) {
        return None;
    }
    Some((Hash::from_hex(hex)?, rest))
}

/// Rewrites every member reference in `v` (a string under one of `HASH_KEYS` that is a full
/// hash, optionally `:N`) to its shortest unambiguous prefix, keeping `:N` (H-4). Other strings,
/// such as a renamed namespace's `old` name, are not full hashes and are left alone; so is a
/// hash that can't be shortened.
pub fn shorten_hashes(cb: &Codebase, v: &mut Value) {
    fn walk(cb: &Codebase, v: &mut Value, memo: &mut HashMap<Hash, String>) {
        match v {
            Value::Object(o) => {
                for (k, x) in o.iter_mut() {
                    if HASH_KEYS.contains(&k.as_str())
                        && let Value::String(s) = x
                        && let Some((h, rest)) = full_ref(s)
                    {
                        let short = memo
                            .entry(h)
                            .or_insert_with(|| cb.short_hash(&h).unwrap_or_else(|_| h.to_string()));
                        *s = format!("{short}{rest}");
                    } else {
                        walk(cb, x, memo);
                    }
                }
            }
            Value::Array(a) => a.iter_mut().for_each(|x| walk(cb, x, memo)),
            _ => {}
        }
    }
    walk(cb, v, &mut HashMap::new());
}

/// Whether a call asked for full hashes (`full_hashes: true`, accepted by every tool).
fn wants_full(input: &Value) -> bool {
    input.get("full_hashes").and_then(Value::as_bool) == Some(true)
}

/// A reply as the call asked for it: its member references short unless `full_hashes`.
fn hashes_as_asked(cb: &Codebase, full: bool, mut reply: Reply) -> Reply {
    if !full && let Ok(v) = &mut reply {
        shorten_hashes(cb, v);
    }
    reply
}

/// `input` as `tool`'s parameters (`mcp.bad_params` if they don't parse).
fn params<P: DeserializeOwned>(tool: &str, input: &Value) -> Result<P, Vec<Diagnostic>> {
    // A tool called with no arguments gets an empty object.
    let input = match input {
        Value::Null => json!({}),
        v => v.clone(),
    };
    serde_json::from_value(input).map_err(|e| {
        one(Diagnostic::new(
            "mcp.bad_params",
            format!("bad parameters for `{tool}`: {e}"),
        ))
    })
}

/// A short tool: it replies at once.
fn run<P: DeserializeOwned>(
    st: &mut State,
    tool: &str,
    input: &Value,
    f: fn(&mut State, P) -> Reply,
) -> Answer {
    Answer::Now(params(tool, input).and_then(|p| f(st, p)))
}

/// A tool that may hand work to the pool, and honours `halt`.
fn run_answer<P: DeserializeOwned>(
    st: &mut State,
    tool: &str,
    input: &Value,
    halt: &Halt,
    f: fn(&mut State, P, &Halt) -> Answer,
) -> Answer {
    match params(tool, input) {
        Ok(p) => f(st, p, halt),
        Err(ds) => Answer::Now(Err(ds)),
    }
}

/// A routed call, for its log line (C5 plan, A8).
struct Call {
    log: PathBuf,
    seq: u64,
    tool: String,
    input: Value,
    start: Instant,
    /// The run's `env_read` flag (F1 spec §6), read when the call is logged: its reply is
    /// final by then.
    redact: Option<Arc<AtomicBool>>,
    /// The caller, taken from `State::log_meta` when the call arrived (BM1).
    meta: crate::log::Meta,
}

impl Call {
    /// Logs the call with its final reply; its result is redacted if its run read an env var.
    fn log(&self, reply: &Reply) {
        crate::log::record(
            &self.log,
            self.seq,
            &self.tool,
            &self.input,
            reply,
            self.start.elapsed().as_millis(),
            self.redact
                .as_ref()
                .is_some_and(|f| f.load(Ordering::Relaxed)),
            &self.meta,
        );
    }
}

/// Runs the tool `tool` on `input` as the server does: a short tool replies at once; `eval`,
/// `check`, `debug_start`, `debug_step`, `debug_eval` and `debug_watch` prepare here and hand
/// their run off the worker (C5 plan A1: `eval` to the pool, a debug command to its session;
/// C5b: `check` to the pool, on a snapshot, its cache rows merged back on the worker). `halt`
/// is the request's cancellation. Each call takes the next `seq`, and is logged when its reply
/// is final (A8): a pooled reply on its pool thread, a last step on the worker after it runs
/// (B6). A panic in the tool, its pooled work or its last step becomes an `internal` error,
/// logged like any other.
pub fn route(st: &mut State, tool: &str, input: Value, halt: Halt) -> Answer {
    st.seq += 1;
    // A handler that runs no code sets no flag: none is inherited from an earlier call.
    st.redact = None;
    let start = Instant::now();
    let dry = is_dry_run(tool, &input);
    let answer =
        catch_unwind(AssertUnwindSafe(|| call(st, tool, &input, &halt))).unwrap_or_else(|p| {
            // The expansion cache may be half-updated. A dry run touches neither it nor debug
            // sessions, and its savepoint is rolled back even on a panic (W1a-A 7). Untested: no
            // tool can be made to panic mid-define without a test hook.
            if !dry {
                st.changed();
            }
            Answer::Now(Err(crashed(&*p)))
        });
    let call = Call {
        log: crate::log::path(&st.path),
        seq: st.seq,
        tool: tool.to_string(),
        input,
        start,
        redact: st.redact.take(),
        meta: std::mem::take(&mut st.log_meta),
    };
    // A reply made on the worker (at once, or a pooled call's last step) gets short hashes
    // (H-4). A reply sent straight from the pool (`Done::Reply`: an eval's value, a debug
    // stop, a check without a merge) is left whole: there is no codebase there, and none of
    // those puts a member hash under `HASH_KEYS`.
    let full = wants_full(&call.input);
    let work = match answer {
        Answer::Now(reply) => {
            let mut reply = hashes_as_asked(&st.cb, full, reply);
            if let Err(ds) = &mut reply {
                explain_failed(&st.failed_defines, ds);
            }
            call.log(&reply);
            return Answer::Now(reply);
        }
        Answer::Later(work) => work,
    };
    Answer::Later(Box::new(move || {
        let done =
            catch_unwind(AssertUnwindSafe(work)).unwrap_or_else(|p| Done::Reply(Err(crashed(&*p))));
        match done {
            // A pooled reply is a runtime fault, never `resolve.unknown_var`: no hint needed.
            Done::Reply(reply) => {
                // Logged before the reply is sent, so a sequential client's lines are in order.
                call.log(&reply);
                Done::Reply(reply)
            }
            Done::OnWorker(last) => Done::OnWorker(Box::new(move |st| {
                let reply = catch_unwind(AssertUnwindSafe(|| last(st))).unwrap_or_else(|p| {
                    // A last step may write the image (a check's merge, C5b), and a panic may
                    // leave a cache half-updated.
                    st.changed();
                    Err(crashed(&*p))
                });
                let mut reply = hashes_as_asked(&st.cb, full, reply);
                if let Err(ds) = &mut reply {
                    explain_failed(&st.failed_defines, ds);
                }
                call.log(&reply);
                reply
            })),
        }
    }))
}

/// Whether `input` asks `tool` (`define`, `update`, `fill` or `patch`) for a dry run (W1a, W1b).
fn is_dry_run(tool: &str, input: &Value) -> bool {
    matches!(tool, "define" | "update" | "fill" | "patch")
        && input.get("dry_run").and_then(Value::as_bool) == Some(true)
}

/// `route`, with pooled work and its last step run before it returns: for tests, the CLI and
/// the debug REPL, which call it from inside a worker job. The pooled work runs on a thread of
/// its own while this one serves the work it sends back (`State::back`: a debug step typing a
/// breakpoint condition), then its last step runs here. An eval or check still takes a pool
/// slot, so it waits while pooled runs hold every slot (tests and the CLI only: the server
/// routes).
pub fn dispatch(st: &mut State, tool: &str, input: Value) -> Reply {
    let (tx, rx) = std::sync::mpsc::channel();
    let outer = std::mem::replace(&mut st.back, Back::new(tx.clone()));
    let answer = {
        // The worker's own `Back` comes back even if `route` panics past its catch: one left
        // here would send to a queue nothing serves.
        let guard = RestoreBack {
            st: &mut *st,
            outer: Some(outer),
        };
        route(guard.st, tool, input, Halt::new())
    };
    let work = match answer {
        Answer::Now(r) => return r,
        Answer::Later(work) => work,
    };
    let done = std::thread::scope(|scope| {
        let thread = std::thread::Builder::new()
            .name("alang-run".into())
            .stack_size(crate::worker::STACK)
            .spawn_scoped(scope, move || {
                // Sent however `work` ends, a panic too, so the loop below stops serving.
                let _stop = StopOnDrop(tx);
                work()
            });
        let thread = match thread {
            Ok(t) => t,
            Err(e) => {
                return Done::Reply(Err(one(Diagnostic::new(
                    "internal",
                    format!("cannot start a run: {e}"),
                ))));
            }
        };
        // Ends with the work: its `Stop`, or every sender gone if it panicked.
        for msg in rx.iter() {
            match msg {
                Msg::Run(run) => serve_run(st, run),
                Msg::Stop => break,
                // Only `Back` sends here.
                Msg::Job(..) => {}
            }
        }
        thread
            .join()
            .unwrap_or_else(|p| Done::Reply(Err(crashed(&*p))))
    });
    match done {
        Done::Reply(r) => r,
        Done::OnWorker(last) => last(st),
    }
}

/// Puts `outer` back as `st`'s `Back` when dropped (`dispatch`).
struct RestoreBack<'a> {
    st: &'a mut State,
    outer: Option<Back>,
}

impl Drop for RestoreBack<'_> {
    fn drop(&mut self) {
        if let Some(outer) = self.outer.take() {
            self.st.back = outer;
        }
    }
}

/// Sends `Msg::Stop` when dropped (`dispatch`'s pooled work ending, or panicking).
struct StopOnDrop(std::sync::mpsc::Sender<Msg>);

impl Drop for StopOnDrop {
    fn drop(&mut self) {
        let _ = self.0.send(Msg::Stop);
    }
}

#[cfg(test)]
fn panics(_st: &mut State, _p: TodoParams) -> Reply {
    panic!("a test panic")
}

#[cfg(test)]
fn panics_later(_st: &mut State, _p: TodoParams, _halt: &Halt) -> Answer {
    Answer::Later(Box::new(|| panic!("a pooled test panic")))
}

fn call(st: &mut State, tool: &str, input: &Value, halt: &Halt) -> Answer {
    let input = input.clone();
    match tool {
        "define" => run(st, tool, &input, define),
        "update" => run(st, tool, &input, update),
        "fill" => run(st, tool, &input, fill),
        "patch" => run(st, tool, &input, patch),
        "eval" => run_answer(st, tool, &input, halt, eval),
        "typeof" => run(st, tool, &input, type_of),
        "view" => run(st, tool, &input, view),
        "dependents" => run(st, tool, &input, dependents),
        "dependencies" => run(st, tool, &input, dependencies),
        "context" => run(st, tool, &input, context),
        "find" => run(st, tool, &input, find),
        "ls" => run(st, tool, &input, ls),
        "history" => run(st, tool, &input, history),
        "rename" => run(st, tool, &input, rename),
        "rename_namespace" => run(st, tool, &input, rename_namespace),
        "todo" => run(st, tool, &input, todo),
        "check" => run_answer(st, tool, &input, halt, check),
        "assumptions" => run(st, tool, &input, assumptions),
        "unassume" => run(st, tool, &input, unassume),
        "debug_start" => run_answer(st, tool, &input, halt, debug::start),
        "debug_step" => run_answer(st, tool, &input, halt, debug::step),
        "debug_break" => match debug::old_break_shape(&input) {
            Some(ds) => Answer::Now(Err(ds)),
            None => run(st, tool, &input, debug::set_break),
        },
        "debug_unbreak" => run(st, tool, &input, debug::unbreak),
        "debug_breaks" => run(st, tool, &input, debug::breaks),
        "debug_frames" => run(st, tool, &input, debug::frames),
        "debug_eval" => run_answer(st, tool, &input, halt, debug::eval),
        "debug_watch" => run_answer(st, tool, &input, halt, debug::watch),
        "debug_unwatch" => run(st, tool, &input, debug::unwatch),
        "debug_snapshot" => run_answer(st, tool, &input, halt, debug::snapshot),
        "debug_snapshots" => run(st, tool, &input, debug::snapshots),
        "debug_rewind" => run_answer(st, tool, &input, halt, debug::rewind),
        "debug_drop" => run(st, tool, &input, debug::drop_snapshot),
        "debug_fork" => run_answer(st, tool, &input, halt, debug::fork),
        "debug_redefine" => run_answer(st, tool, &input, halt, debug::redefine),
        "debug_end" => run(st, tool, &input, debug::end),
        "notes" => run(st, tool, &input, notes),
        "note_add" => run(st, tool, &input, note_add),
        "note_edit" => run(st, tool, &input, note_edit),
        "note_delete" => run(st, tool, &input, note_delete),
        "build" => run(st, tool, &input, build),
        "lib_install" => run(st, tool, &input, lib_install),
        "lib_upgrade" => run(st, tool, &input, lib_upgrade),
        "lib_remove" => run(st, tool, &input, lib_remove),
        "libs" => run(st, tool, &input, libs),
        #[cfg(test)]
        "__panic" => run(st, tool, &input, panics),
        #[cfg(test)]
        "__panic_later" => run_answer(st, tool, &input, halt, panics_later),
        _ => Answer::Now(Err(one(Diagnostic::new(
            "mcp.unknown_tool",
            format!("there is no tool `{tool}`"),
        )
        .hint(format!("the tools are: {}", TOOLS.join(", ")))))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::worker::Worker;

    fn results(statuses: &[Status]) -> Vec<CheckResult> {
        statuses
            .iter()
            .enumerate()
            .map(|(i, &status)| CheckResult {
                property: format!("f/p{i}"),
                status,
                counterexample: None,
                fault: None,
                seed: 0,
                trials: 0,
                discarded: None,
                warnings: Vec::new(),
                drifted: false,
                evidence: None,
                proof: None,
            })
            .collect()
    }

    #[test]
    fn a_spec_status_comes_from_its_results() {
        use Status::*;
        for (statuses, want) in [
            (&[][..], "none"),
            (&[Unchecked][..], "unchecked"),
            (&[Passed, Unimplemented][..], "unchecked"),
            (&[Passed, Passed][..], "checked"),
            (&[Failed][..], "failing"),
            (&[BudgetExceeded][..], "failing"),
            (&[TypeMismatch][..], "failing"),
            (&[Effectful][..], "failing"),
            // A failure outweighs a missing verdict.
            (&[Passed, Unchecked, Failed][..], "failing"),
        ] {
            assert_eq!(spec_status(&results(statuses)), want, "{statuses:?}");
        }
    }

    #[test]
    fn a_full_ref_is_64_lowercase_hex_and_an_optional_index() {
        let hex = "0123456789abcdef".repeat(4);
        let h = Hash::from_hex(&hex).unwrap();
        assert_eq!(full_ref(&hex), Some((h, "")));
        assert_eq!(full_ref(&format!("{hex}:3")), Some((h, ":3")));
        for bad in [
            format!("{hex}:"),
            format!("{hex}:x"),
            hex.to_uppercase(),
            format!("{hex}0"),
            hex[..63].to_string(),
            "geo.area".to_string(),
        ] {
            assert_eq!(full_ref(&bad), None, "{bad}");
        }
    }

    #[test]
    fn a_failed_check_becomes_one_unchecked_entry() {
        let e = checks_value(&Err("store.broken: boom".to_string()));
        assert_eq!(e[0]["status"], "unchecked");
        assert_eq!(e[0]["fault"], "store.broken: boom");
        assert_eq!(e[0]["property"], Value::Null);
        assert_eq!(checks_value(&Ok(vec![])), json!([]));
        let p = catch_unwind(|| panic!("x"));
        assert_eq!(caught(p), Err("internal: the checker panicked".to_string()));
        assert_eq!(
            caught(Ok(Err(Diagnostic::new("store.broken", "boom")))),
            Err("store.broken: boom".to_string())
        );
    }

    #[test]
    fn run_limits_are_clamped() {
        // An eval asking for 600 s gets 60 s (C5 B7); waiting that out would take a minute.
        let c = limits(Some(u64::MAX), Some(600_000), Config::default());
        assert_eq!(c.max_steps, MAX_STEPS);
        assert_eq!(c.timeout, Duration::from_millis(MAX_TIMEOUT_MS));
        let c = limits(Some(0), Some(0), Config::default());
        assert_eq!((c.max_steps, c.timeout), (1, Duration::from_millis(1)));
        let c = limits(None, None, Config::default());
        let d = Config::default();
        assert_eq!((c.max_steps, c.timeout), (MAX_STEPS, d.timeout));
        let c = limits(Some(7), Some(300), Config::default());
        assert_eq!((c.max_steps, c.timeout), (7, Duration::from_millis(300)));
    }

    #[test]
    fn a_clamped_limit_is_noted_on_its_fault() {
        // Running into either cap for real takes too long (a minute, or a billion steps).
        let p = |max_steps, timeout_ms| EvalParams {
            expr: String::new(),
            max_steps,
            timeout_ms,
            seed: None,
            clock: None,
        };
        let faults = || {
            vec![
                Diagnostic::new("eval.budget_exceeded", "out of steps")
                    .hint("in f\n\noutput before the fault:\nhi\n"),
                Diagnostic::new("eval.timeout", "out of time"),
                Diagnostic::new("eval.division_by_zero", "boom"),
            ]
        };
        let hints = |c: Capped| -> Vec<Option<String>> {
            c.note(faults()).into_iter().map(|d| d.hint).collect()
        };
        let both = hints(Capped::of(&p(
            Some(MAX_STEPS + 1),
            Some(MAX_TIMEOUT_MS + 1),
        )));
        assert_eq!(
            both,
            [
                Some(
                    "max_steps is at most 1000000000\n\nin f\n\noutput before the fault:\nhi\n"
                        .to_string()
                ),
                Some("timeout_ms is at most 60000".to_string()),
                None,
            ]
        );
        // At the cap, or not asked for, nothing was clamped.
        let none = hints(Capped::of(&p(Some(MAX_STEPS), None)));
        let plain: Vec<_> = faults().into_iter().map(|d| d.hint).collect();
        assert_eq!(none, plain);
    }

    #[test]
    fn a_panicking_tool_is_logged() {
        let tmp = tempfile::Builder::new()
            .prefix("alang-mcp-panic-")
            .tempdir()
            .unwrap();
        let dir = tmp.path();
        let w = Worker::open(dir.join("code.db")).unwrap();
        let r = w.call_blocking(|st| dispatch(st, "__panic", json!({})));
        let ds = r.unwrap_err();
        assert_eq!(ds[0].code, "internal");
        assert!(ds[0].message.contains("a test panic"), "{}", ds[0].message);
        let log = std::fs::read_to_string(crate::log::path(&dir.join("code.db"))).unwrap();
        let line: Value = serde_json::from_str(log.lines().next().unwrap()).unwrap();
        assert_eq!(line["tool"], "__panic");
        assert_eq!(line["seq"], 1);
        assert_eq!(line["errors"], json!(["internal"]));
        // The worker carries on.
        let r = w.call_blocking(|st| dispatch(st, "todo", json!({})));
        assert_eq!(r.unwrap(), json!({"items": []}));
    }

    #[test]
    fn a_panic_in_pooled_work_is_logged() {
        let tmp = tempfile::Builder::new()
            .prefix("alang-mcp-panic-later-")
            .tempdir()
            .unwrap();
        let dir = tmp.path();
        let w = Worker::open(dir.join("code.db")).unwrap();
        let r = w.request_blocking(|st| route(st, "__panic_later", json!({}), Halt::new()));
        let ds = r.unwrap_err();
        assert_eq!(ds[0].code, "internal");
        assert!(
            ds[0].message.contains("a pooled test panic"),
            "{}",
            ds[0].message
        );
        let log = std::fs::read_to_string(crate::log::path(&dir.join("code.db"))).unwrap();
        let line: Value = serde_json::from_str(log.lines().next().unwrap()).unwrap();
        assert_eq!(line["tool"], "__panic_later");
        assert_eq!(line["errors"], json!(["internal"]));
        let r = w.call_blocking(|st| dispatch(st, "todo", json!({})));
        assert_eq!(r.unwrap(), json!({"items": []}));
    }
}

#[cfg(test)]
mod fs_policy_tests {
    use super::*;

    #[test]
    fn a_bare_image_name_is_confined_to_the_process_cwd() {
        let FsPolicy::Confined(s) = fs_policy(false, Path::new("code.db"), Path::new("")) else {
            panic!("not confined");
        };
        let cwd = std::env::current_dir().unwrap().canonicalize().unwrap();
        assert_eq!(s.root(), cwd.as_path());
    }

    #[test]
    fn a_vanished_directory_refuses_everything() {
        let dir = Path::new("/nonexistent-alang-test-dir");
        let FsPolicy::Confined(s) = fs_policy(false, &dir.join("code.db"), dir) else {
            panic!("not confined");
        };
        assert!(s.resolve("/", alang_interp::sandbox::Access::Read).is_err());
        assert_eq!(s.root(), dir);
    }

    #[test]
    fn allow_fs_keeps_only_the_protection() {
        use alang_interp::sandbox::{Access, Verdict};
        let tmp = tempfile::Builder::new()
            .prefix("alang-fs-policy-")
            .tempdir()
            .unwrap();
        let dir = tmp.path();
        let db = dir.join("code.db");
        std::fs::write(&db, "").unwrap();
        let FsPolicy::Confined(s) = fs_policy(true, &db, dir) else {
            panic!("no sandbox");
        };
        assert_eq!(s.cwd(), None);
        assert!(s.resolve("/etc/hosts", Access::Read).is_ok());
        let r = s.resolve(db.to_str().unwrap(), Access::Write);
        assert_eq!(r, Err(Verdict::Protected));
    }
}

#[cfg(test)]
mod row_target_tests {
    use super::*;

    fn item(kind: Kind, name: &str) -> Item {
        Item {
            kind,
            name: name.to_string(),
            hash: Hash([0; 32]),
            idx: 0,
            type_text: String::new(),
            notes: 0,
            matched_notes: Vec::new(),
        }
    }

    /// DX1 review: a name with a `/` is split only for spec and law rows, and at the last `/`.
    #[test]
    fn only_spec_and_law_rows_split_at_their_last_slash() {
        assert_eq!(row_target(&item(Kind::Term, "lib.p.a/b.f")), "lib.p.a/b.f");
        assert_eq!(
            row_target(&item(Kind::Spec, "lib.p.a/b.f/ok")),
            "lib.p.a/b.f"
        );
        assert_eq!(
            row_target(&item(Kind::Law, "lib.p.a/b.f/ok")),
            "lib.p.a/b.f"
        );
        assert_eq!(row_target(&item(Kind::Law, "lib.p.law")), "lib.p.law");
        // A term in the namespace `lib.p.a/b` is counted there, not kept as one of `lib.p`'s.
        let (items, counts) = summarise(
            vec![
                item(Kind::Term, "lib.p.a/b.f"),
                item(Kind::Spec, "lib.p.a/b.f/ok"),
                item(Kind::Term, "lib.p.g"),
            ],
            "lib.p",
        );
        assert_eq!(
            items.iter().map(|i| i.name.as_str()).collect::<Vec<_>>(),
            ["lib.p.g"]
        );
        assert_eq!(counts, [("lib.p.a/b".to_string(), 2)]);
    }
}
