# alang

alang is a small, strictly typed functional language built to be written by agents. Its syntax
is canonical S-expressions (one way to write each construct), and its types are Hindley–Milner
with GADTs. Code does not live in files: it lives in a codebase, a content-addressed image of
hashed definitions in one SQLite file, which you change through an MCP server or the `alang`
CLI. Definitions run in an interpreter (`eval`) or compile to native executables through LLVM
(`build`). Specs, laws and `refines` state properties that are checked on generated inputs
(sampled, or exhaustively up to a size), and a human can lock them so agents can't weaken them.
There are namespaces, read-only libraries (every new image gets `lib.std`), and structured
concurrency (scopes, tasks, channels, mutexes), and effects you declare yourself, with
handlers.

To learn the language itself, run `alang guide`: it prints the same instructions the MCP server
gives an agent.

## Building and installing

```sh
cargo install --path crates/alang-cli
```

This installs the `alang` binary. SQLite is bundled; nothing else is needed to define, evaluate
or check code.

Native builds (`alang build`, the MCP `build` tool) need clang, LLVM 17 or newer, with a
working C toolchain. alang uses the first `clang` on `PATH`, or the binary named by `ALANG_CLANG`.

The native runtime's sanitizer checks (`ALANG_SANITIZE`) need Linux: TSan and ASan don't run
on macOS 26. `scripts/sanitize-linux.sh [PROGRAM.alang ...]` runs them in Docker: the
sanitizer tests, then each program's `main` built with both sanitizers and run under 8 workers.

### Upgrading

Images made before user effects (V7, image format 2) are refused with `store.needs_migration`
until you copy them into the current format with `alang migrate OLD NEW`. The old file is left
untouched; open the new one afterwards. Images made before effect rows (V3) are re-hashed. From
a format 1 image, every name keeps its hash, except a wrapper of `spawn`, `timeout` or `race`
whose scheme quantifies the thunk's effect row: it gets a new hash. A definition that uses a
word reserved since (`effect` and `handle` in V7), as its name or as a local name, fails the
migration with `parse.reserved_word`. Rename or update it with the alang that made the image,
then migrate again.

## Using it from Claude Code

Register the server, giving the absolute path of the codebase file (it is created if missing):

```sh
claude mcp add alang -- alang serve --codebase /abs/path/app.alang
```

`alang serve` speaks MCP over stdio. A stdio server is launched by its client, which owns its
stdin and stdout, so you can't start `alang serve` in a terminal and have Claude Code connect to
it later. Claude Code starts it when a session needs it.

Every tool call is logged as one JSON line to `interactions.jsonl` next to the codebase file.

The tools are `define`, `update`, `eval`, `typeof`, `view`, `ls`, `find`, `dependents`,
`dependencies`, `history`, `rename`, `rename_namespace`, `check`, `todo`, `assumptions`,
`unassume`, `notes`, `note_add`, `note_edit`, `note_delete`, `build`, `libs`, `lib_install`,
`lib_upgrade` and `lib_remove`.

**Don't write to an image from the CLI while an MCP session has it open.** The server keeps
state in memory, such as its cache of expanded splices, that a write from another process
doesn't invalidate. Close the session first, or restart the server afterwards.

## Effects and handlers

`(effect …)` declares an effect and its operations. Calling an operation adds the effect's label
to the caller's row, as `println` adds `io`. `(handle BODY CLAUSE …)` runs BODY. When BODY calls an
operation, the matching clause runs instead, and its last parameter is the continuation: calling
it resumes BODY at the operation, with its argument as the operation's result.

```lisp
(effect (State s) (get : (-> s)) (put : (-> s Unit)))
(def incr (fn () (put (+ (get) 1))))          ; (-> Unit (! [(State Int)] Unit))
(def counter (fn ()
  ((handle (let ((u (incr))) (get))
     (get (k) (fn (s) ((k s) s)))
     (put (v k) (fn (s) ((k unit) v)))
     (return (x) (fn (s) x)))                 ; optional; the identity by default
   41)))                                      ; (counter) is 42
```

The rules:

- **Handlers are deep.** A resumed body runs under the same handler, so its later operations
  reach the same clauses. The innermost handler of an effect handles it.
- **A continuation resumes at most once.** A second resume faults with `eval.resumed_twice`. A
  continuation that is never resumed is dropped, and the body's frames are unwound.
- **User effects don't cross tasks.** The thunks of `spawn`, `timeout` and `race` run on another
  task, out of reach of the caller's handlers, so they may not perform a user effect; handle it
  inside the thunk. `scope` and `with-mutex` callbacks run on the current task and may.
- **What runs must handle everything.** `main`, an evaluated expression (`eval`, `debug_start`),
  a property and a top-level value (a CAF) may not leave a user effect unhandled.

Only declared effects can be handled; `io`, `st`, `exn`, `div` and `async` can't. `debug_eval`
refuses an expression that performs one it doesn't handle itself, because it runs apart
from the paused program's handlers.

The new error codes:

| Code | Meaning |
| --- | --- |
| `type.unhandled_effect` | `main`, an evaluated expression, a property, a CAF or a task thunk has a user effect left in its row. |
| `type.handler_ops` | A `handle` is missing an operation, names one twice or names a foreign one, or an effect has no operations. After an `update` of the effect, its handlers go to `todo` with this code. |
| `eval.resumed_twice` | A continuation was resumed a second time. |

Two things to know:

- **Cycles leak.** A clause that stores its continuation in a `Ref` that the continuation itself
  captures makes a reference cycle, and the cycle is never freed. Natively, `ALANG_CHECK_LEAKS=1`
  reports it at exit. The interpreter's leak check does not.
- **The cost.** Natively a `handle` costs about 290 ns, mostly in setting up the body's fiber.
  Code without handlers pays nothing for them.

## The CLI

Every command but `guide` and `migrate` takes `--codebase <file>` (or `--codebase=<file>`). Diagnostics go to
stderr as one JSON object per line. Exit status: 0 on success, 1 on diagnostics, 2 on a usage
error, 101 on an `eval.*` fault, and `n` when the evaluated program calls `exit n`.
`alang --help` lists the exact syntax.

| Command | What it does |
| --- | --- |
| `alang guide` | Print the language guide (the MCP server's agent instructions). |
| `alang migrate OLD NEW` | Copy an image made by an older alang into a new file in the current format (the old file is untouched). |
| `alang serve` | Run the MCP server on stdio. Creates the codebase if missing. |
| `alang define <source-file>` | Add the forms in a file. Creates the codebase if missing. |
| `alang eval [--seed n] [--real-clock] '<expr>'` | Type-check and run an expression in the interpreter. `--seed` picks the interleaving of spawned tasks (default 0); `--real-clock` makes `sleep` really wait. |
| `alang check [name] [--trials n] [--seed s\|random] [--exhaustive]` | Run specs and laws; exits 1 unless every property passed. |
| `alang check --adequacy [--target <def>] <name>` | Mutation-test a passing spec or law; exits 1 unless every mutant was killed. |
| `alang build --main <name> -o <out>` | Compile a `(-> Unit Unit)` definition to a native executable. |
| `alang find [--docs] <pattern>` | Search definitions by type, or note text with `--docs`. |
| `alang notes <name>` | Print a name's notes. |
| `alang note add\|edit\|rm …` | Add, replace or delete a note (text from a file or `-`). |
| `alang lock <name>` / `unlock <name>` / `locks` | Approve, un-approve and list locked specs, laws and assumptions (see below). |
| `alang assumptions` | List every `(assume-total NAME)` claim: `NAME<TAB>current` or `NAME<TAB>stale`, with `<TAB>locked` or `<TAB>drifted` when locked. |
| `alang export <dir>` | Write the codebase as source files, notes, locks and library bundles, for git. Refuses while `todo` has entries. |
| `alang import <dir>` | Build a new codebase file from an exported directory. |
| `alang lib install\|upgrade\|remove\|ls\|pack\|unmount …` | Manage libraries (bundles made by `lib pack`, or `builtin` for std). |

`eval` and `build` need an existing codebase. `import` refuses an existing one.

## Locks

Locks record a human's approval of a property. `alang lock <name>` locks a definition's spec
properties and its `(assume-total name)` claim (or one property, `name/prop`, or a law) as they
are now. Agents can then add new properties but can't change or remove locked ones. When a
helper a locked property depends on changes, the lock is marked drifted and shows up in `todo`
as `spec.locked_drift`; the human reviews it and runs `alang lock` again to re-approve, or
`alang unlock` to drop it.
`alang locks` lists every lock with its state.

Locking is CLI-only on purpose: the MCP server has no tool to lock or unlock, so an agent can't
approve its own properties.

## Environment variables

| Variable | Effect |
| --- | --- |
| `ALANG_CLANG` | Path to the clang used for native builds (default: `clang` on `PATH`). |
| `ALANG_CHECK_TIME_MS` | Time budget, in milliseconds, for property checks: those `define`/`update` run, `check`, and `check --adequacy` (CLI and server). |
| `ALANG_SANITIZE` | `thread` or `address`: build native executables with that sanitizer. |
| `ALANG_THREADS` | Worker threads in a native executable (1–1024; default: the number of cores). |
| `ALANG_IO_THREADS` | File and stdin IO threads in a native executable (1–64; default 4). |
| `ALANG_CHECK_LEAKS` | `1`: a native executable fails with status 101 if objects are still live at exit (a runtime debugging aid). |
