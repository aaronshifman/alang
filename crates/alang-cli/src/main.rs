//! The `alang` command.
//!
//! ```text
//! alang guide
//! alang migrate <old-file> <new-file>
//! alang serve  --codebase <file> [--allow-net] [--allow-fs]
//! alang define --codebase <file> <source-file|-> [--dry-run] [--json [--full-hashes]]
//! alang update --codebase <file> <name> <source-file|-> [--dry-run] [--json [--full-hashes]]
//! alang fill   --codebase <file> <name> <hole> <source-file|-> [--dry-run] [--json [--full-hashes]]
//! alang patch  --codebase <file> <name> <path> <source-file|-> [--at <hash>] [--dry-run]
//!              [--json [--full-hashes]]
//! alang eval   --codebase <file> [--seed n] [--real-clock] '<expr>'
//! alang debug  --codebase <file> ('<expr>' | --replay <property> [--implementation <name>])
//!              [--break <path> [--when <expr>]]... [--max-steps n] [--timeout-ms n]
//! alang check  --codebase <file> [name] [--trials n] [--seed s|random] [--exhaustive]
//!              [--prove]
//! alang check  --codebase <file> --adequacy [--target <def>] <name>
//! alang lock   --codebase <file> <name>
//! alang unlock --codebase <file> <name>
//! alang locks  --codebase <file>
//! alang assumptions --codebase <file>
//! alang notes  --codebase <file> <name>
//! alang note   add  --codebase <file> <name> <text-file|->
//! alang note   edit --codebase <file> <name> <id> <text-file|->
//! alang note   rm   --codebase <file> <name> <id>
//! alang view   --codebase <file> <name> [--json [--full-hashes]]
//! alang context --codebase <file> <name> [--json [--full-hashes]]
//! alang ls     --codebase <file> [prefix] [--namespace <ns>] [--include-libs] [--kinds K,…] [--json [--full-hashes]]
//! alang typeof --codebase <file> '<expr>' [--json [--full-hashes]]
//! alang find   --codebase <file> [--docs] [--namespace <ns>] [--include-libs] [--kinds K,…] [--json [--full-hashes]] <pattern>
//! alang build  --codebase <file> --main <name> -o <out>
//! alang export --codebase <file> <dir>
//! alang import --codebase <file> <dir>
//! alang lib install --codebase <file> <bundle-dir|builtin> [--as <mount>]
//! alang lib upgrade --codebase <file> <mount> <bundle-dir|builtin> [--dry-run] [--full-hashes]
//! alang lib remove  --codebase <file> <mount> [--force]
//! alang lib ls      --codebase <file>
//! alang lib pack    --codebase <file> <namespace> <out-dir> [--name <n>] [--version <v>]
//! alang lib unmount --codebase <file> <mount> --keep
//! alang --help
//! ```
//!
//! Diagnostics go to stderr as one JSON object per line. Exit status: 0 on success, 1 on
//! diagnostics, 2 on a usage error, 101 on an `eval.*` or `splice.io` fault, and `n` (or 255 when
//! `n` is outside 0–255) when the evaluated program calls `exit n`. `debug` exits with 0, or 1 if
//! the last run faulted (a rewind or fork replaces it) or its diagnostics stopped it; the
//! program's `exit n` is shown (`exit n`), not passed on.

#![allow(clippy::result_large_err)]

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use alang_interp::{Config, EvalOutcome, ProcessIo, prepare_eval};
use alang_mcp::{Options, Reply, State, Worker};
use alang_store::Kind;
use alang_syntax::Diagnostic;
use serde_json::{Value, json};

use alang_mcp::tools::{
    self, DefineParams, FillParams, FindParams, LsParams, NameParams, PatchParams, TypeofParams,
    UpdateParams,
};
use alang_mcp::tree;

mod debug;
mod render;

const USAGE: &str = "usage:
  alang guide
  alang migrate <old-file> <new-file>
  alang serve  --codebase <file> [--allow-net] [--allow-fs]
  alang define --codebase <file> <source-file|-> [--dry-run] [--json [--full-hashes]]
  alang update --codebase <file> <name> <source-file|-> [--dry-run] [--json [--full-hashes]]
  alang fill   --codebase <file> <name> <hole> <source-file|-> [--dry-run] [--json [--full-hashes]]
  alang patch  --codebase <file> <name> <path> <source-file|-> [--at <hash>] [--dry-run]
               [--json [--full-hashes]]
  alang eval   --codebase <file> [--seed n] [--real-clock] '<expr>'
  alang debug  --codebase <file> ('<expr>' | --replay <property> [--implementation <name>])
               [--break <path> [--when <expr>]]... [--max-steps n] [--timeout-ms n]
  alang check  --codebase <file> [name] [--trials n] [--seed s|random] [--exhaustive]
               [--prove]
  alang check  --codebase <file> --adequacy [--target <def>] <name>
  alang lock   --codebase <file> <name>
  alang unlock --codebase <file> <name>
  alang locks  --codebase <file>
  alang assumptions --codebase <file>
  alang notes  --codebase <file> <name>
  alang note   add  --codebase <file> <name> <text-file|->
  alang note   edit --codebase <file> <name> <id> <text-file|->
  alang note   rm   --codebase <file> <name> <id>
  alang view   --codebase <file> <name> [--json [--full-hashes]]
  alang context --codebase <file> <name> [--json [--full-hashes]]
  alang ls     --codebase <file> [prefix] [--namespace <ns>] [--include-libs] [--kinds K,…] [--json [--full-hashes]]
  alang typeof --codebase <file> '<expr>' [--json [--full-hashes]]
  alang find   --codebase <file> [--docs] [--namespace <ns>] [--include-libs] [--kinds K,…] [--json [--full-hashes]] <pattern>
  alang build  --codebase <file> --main <name> -o <out>
  alang export --codebase <file> <dir>
  alang import --codebase <file> <dir>
  alang lib install --codebase <file> <bundle-dir|builtin> [--as <mount>]
  alang lib upgrade --codebase <file> <mount> <bundle-dir|builtin> [--dry-run] [--full-hashes]
  alang lib remove  --codebase <file> <mount> [--force]
  alang lib ls      --codebase <file>
  alang lib pack    --codebase <file> <namespace> <out-dir> [--name <n>] [--version <v>]
  alang lib unmount --codebase <file> <mount> --keep
  alang --help

`alang guide` prints the language guide (the MCP server's agent instructions).

`serve` runs the MCP server on stdin and stdout. Its `eval` and debug sessions reach only
loopback addresses (a refusal is `(Err (NotAllowed))`, with a `net.not_allowed` note);
`--allow-net` lets them reach any host. They also use files only under the codebase file's
directory tree (relative paths resolve against the server's cwd when it is inside, else the
directory), and never write the codebase, its SQLite files, its
interaction log (`<file>.interactions.jsonl`) or an export directory: a refusal is
`(Err (Other \"not allowed\"))`, with an `fs.not_allowed` note. `--allow-fs` lifts the directory
limit; the codebase's own files stay protected. The CLI's own `eval` is unrestricted; its
`debug` uses any path but, like `--allow-fs`, never writes the codebase's own files.

`alang migrate` copies an image of format 5 (S1), 6 (L1's data options), 7 (N6's TLS names), 8
(Y1's keywords), 9 (N7a's catch-fault, within and real-path), 10 (LR1's letrec), 11 (V8's
effect laws and conformances) or the current one (12, TH1's typed holes) into
a new file in the current format, by export and import, resolving and inferring every source again; fresh locks and notes follow their
definitions to new hashes. The old file is left untouched, and an image without std gains the
builtin std; one with std keeps its copy until `alang lib upgrade --codebase NEW lib.std
builtin`, which, from std 0.4.0, puts code that takes a Map or Set apart or builds one outside
std.map or std.set in todo (`resolve.opaque_ctor`). Opening a format-5, 6, 7, 8, 9, 10 or 11
image says to migrate it (`store.needs_migration`). Migrating an older image is refused with
`parse.reserved_word`, with every use listed, when a source (a library's included) uses a word
that became a keyword after its format (do, cond, else or ->> in format 8; letrec in format 10)
where a keyword can't stand (as a local binder, a type variable, an un-namespaced name or
operation, a library's name at its root, or as the last segment of a name that also uses
internal names), or, below format 12, any symbol with a segment starting with `?` (now a
typed hole). Other namespaced names such as geo.do print in full and migrate. Export refuses
anything it can't write back with `export.unprintable`. An image from before S1 (format 4 or
older) is refused with `store.needs_rewrite`: export it with the alang that made it, edit the
sources to the new argument order (an operation takes the value it works on last: (take n xs),
(send v ch)), change the first line of DIR/.alang-export to `alang-export 2`, delete
DIR/libs/lib/std (the new image gets the current std), edit and re-mark any other bundle under
DIR/libs the same way, and import it into a new image; when the import refuses a bundle with
`lib.state_mismatch`, set `state` in that bundle's lib.toml (and in its parent's [deps.NAME]
entry, if nested) to the hash the error reports and import again. A tree with no libs/lib/std
(even if std is mounted elsewhere) gets the builtin std at lib.std.

`debug` runs an expression paused (or, with `--replay`, a property's most recent failing
check, paused at its entry) and reads commands from stdin, one per line: `s` step, `n` next,
`f` finish, `c` continue, `b PATH [when EXPR]` / `b -ID` set / remove a breakpoint (PATH is a
definition's name, its entry, or a node path as locations print it, `f/body/fn-body/then`;
it stops only when EXPR, a Bool typed in that frame, is true), `bl` list breakpoints and
watches, `w EXPR [I]` / `w@K EXPR [I]` / `w -ID` watch the Ref or Array EXPR gives in frame
0 / K (or its element I) / remove a watch: the run stops after a write that changes it, `bt`
frames and locals, `p EXPR` / `p@K EXPR` evaluate in frame 0 / K, `snapshot [NAME]` /
`snapshots` / `rewind NAME` / `drop NAME` take, list, return to and drop snapshots of the
paused session (a program that ends with snapshots keeps the REPL open), `fork NAME [LOCAL
EXPR]…` goes on in a new session from a snapshot with those locals set, `redefine NAME FILE
[--commit]` runs FILE's def form (relative to the cwd) for every new call of NAME in this
session only, at once at a pause, else from the next rewind (`--commit` also updates the
codebase, printing what `update` prints, and keeps the session), `q` quit (as does end of
input). `--break PATH [--when EXPR]` (repeatable) sets breakpoints before the run starts.
Errors are diagnostics on stderr and the REPL goes on. The program's output is printed before
each stop (ending in a newline); its stderr shares stderr with the diagnostics. `debug` exits
with 0, or 1 if the last run faulted (a rewind or fork replaces it), the session could not
start, stdin could not be read, or the session vanished (idle, stale or evicted); the
program's `exit n` is printed as `exit n`, not passed on.

`--codebase=<file>` also works. `define` and `serve` create the codebase if it is missing;
`eval` and `build` need an existing one. `check` runs specs and laws (without a name, not
those of installed libraries) and exits with 1 unless every property passed. `--exhaustive`
runs each property on every input up to a size that grows until the time (30 s) runs out.
`--prove` also tries to prove each property with an SMT solver (z3, or `ALANG_SMT`): a proved
one prints `passed (proved)`; any other keeps its evidence and adds `; proof: STATUS (why)`.

`lock` approves a spec's properties (or a law) as they are now: agents can no longer change or remove them. `check --adequacy` mutates the implementation and exits with 1 if a mutant survived, time ran out before every mutant was tried, or no mutant ran (mutants dropped because they did not fit or were equivalent, and those past the cap, are only counted; a subject with no mutants passes); it refuses a spec that does not already pass. `ALANG_CHECK_TIME_MS` also sets its time budget. `unlock` on a spec or law with nothing locked is not an error; on a name with no spec or law, it is. `lock` on a definition also locks its `(assume-total NAME)` claim. `assumptions` lists those claims, one `NAME<TAB>current|stale` line each, with `<TAB>locked` or `<TAB>drifted` when locked.

`update` replaces one name (a spec by its target's name), as the MCP tool does. `fill` replaces
one typed hole (`?` or `?name`) of a definition, <hole> being its number or name as `view`
shows it, and prints what `update` prints. `patch` replaces the expression at a node path (as
errors print it) and prints what `update` prints; `--at` refuses with `patch.stale` if the name
changed since that hash (`patch.bad_at` if it is not a hash prefix as results print one).
`--dry-run` on `define`, `update`, `fill` and `patch` does all their work, checks included, prints
the same (with \"dry_run\": true under `--json`, else a last line `dry run: nothing changed`)
and keeps nothing; it needs an existing codebase. `view`, `context`, `ls`, `find` and `typeof`
are the MCP tools (`context`: one name's type, dependencies, dependents with todo reasons,
note and hole counts, spec status and locks, without source);
`--json` prints the tool's result as one JSON line, with hashes as
the tool gives them (the shortest unambiguous prefix, 8+ hex digits); `--full-hashes` prints
64-hex ones.
`find` with a bare word matches names (substring), with a parenthesised pattern types; a bare
capitalised type name does both. A prefix or pattern starting with `lib.` includes libraries;
`--include-libs` includes them always.
Under `lib.`, specs, laws, assumptions and internal names are left out and counted on a last
line; `--kinds` lists the kinds named. A broad prefix (`lib.std.`) lists each library namespace
with its count.

`export` writes one source file per name under <dir> (for git; a namespaced name under a `(namespace …)` header with short names), and notes as
Markdown under <dir>/docs, and locks in <dir>/locks.txt; each installed library goes to
<dir>/libs/<mount segments>/ as a bundle instead of per-name files. It refuses while `todo` has
entries other than holes' (`type.hole`, `type.hole_dependency`), and while a library migrate kept has a name a later built-in now hides
(`resolve.reserved_name`; upgrade it first). `import` builds a new codebase file from such a
directory, installing its libraries first.

`lib` manages libraries: bundles made by `lib pack`, installed read-only under `lib.NAME` (or
`--as <mount>`). `upgrade` swaps in a new version and moves the code that uses it, printing a
JSON report (`--dry-run` only reports), with short hashes unless `--full-hashes`. `remove` refuses while code uses the library, unless
`--force`, which puts that code in `todo`. `unmount --keep` keeps the names as editable code.
Unmount, export and pack refuse a library migrate kept with a name a later built-in now hides
(`resolve.reserved_name`): upgrade it first.
`pack` needs `--version` unless the namespace is itself a mounted library.";

/// The exit status for diagnostics that are not faults.
const ERROR: u8 = 1;
/// The exit status for a usage error.
const USAGE_ERROR: u8 = 2;
/// The exit status for a runtime fault (`eval.*` or `splice.io`).
const FAULT: u8 = 101;

/// The commands that take `--json`.
const JSON_COMMANDS: &[&str] = &[
    "define", "update", "fill", "patch", "view", "ls", "find", "typeof", "context",
];

#[derive(Debug, Default)]
struct Args {
    codebase: Option<PathBuf>,
    main: Option<String>,
    out: Option<PathBuf>,
    trials: Option<u32>,
    seed: Option<String>,
    /// `--docs` was given (`find` searches note text).
    docs: bool,
    /// `--adequacy` was given (`check` mutates the implementation).
    adequacy: bool,
    /// `--target <def>` (`check --adequacy` on a law).
    target: Option<String>,
    /// `--exhaustive` was given (`check` enumerates inputs by size).
    exhaustive: bool,
    /// `--prove` was given (`check` also tries an SMT proof).
    prove: bool,
    /// `--as <mount>` (`lib install`).
    mount_as: Option<String>,
    /// `--dry-run` was given (`define`, `update`, `fill`, `patch` and `lib upgrade` keep
    /// nothing).
    dry_run: bool,
    /// `--at <hash>` (`patch` refuses with `patch.stale` if the name moved off it, and
    /// `patch.bad_at` if it is not a hash prefix).
    at: Option<String>,
    /// `--force` was given (`lib remove` puts users in todo).
    force: bool,
    /// `--keep` was given (`lib unmount` keeps the names).
    keep: bool,
    /// `--name <n>` (`lib pack`).
    name: Option<String>,
    /// `--version <v>` (`lib pack`).
    version: Option<String>,
    /// `--replay <property>` (`debug`).
    replay: Option<String>,
    /// `--implementation <name>` (`debug --replay`).
    implementation: Option<String>,
    /// `--max-steps <n>` (`debug`).
    max_steps: Option<u64>,
    /// `--timeout-ms <n>` (`debug`).
    timeout_ms: Option<u64>,
    /// `--break <path>`, each with the `--when <expr>` after it (`debug`).
    breaks: Vec<(String, Option<String>)>,
    /// `--real-clock` was given (`eval` runs on wall time).
    real_clock: bool,
    /// `--allow-net` was given (`serve`'s eval and debug sessions reach any host).
    allow_net: bool,
    /// `--allow-fs` was given (`serve`'s eval and debug sessions use any path).
    allow_fs: bool,
    /// `--json` was given (`define`, `update`, `fill`, `patch`, `view`, `ls`, `find`, `typeof`
    /// and `context` print the MCP tool's reply).
    json: bool,
    /// `--full-hashes` was given (with `--json`: 64-hex hashes, not the shortest prefixes).
    full_hashes: bool,
    /// `--namespace <ns>` (`ls` and `find` look only in `ns`).
    namespace: Option<String>,
    /// `--include-libs` was given (`ls` and `find` also look in installed libraries).
    include_libs: bool,
    /// `--kinds a,b` (`ls`, `find`): the kinds to list.
    kinds: Option<String>,
    positional: Vec<String>,
    /// `-h` or `--help` was given.
    help: bool,
}

impl Args {
    /// How a report command prints, from `--json` and `--full-hashes`.
    fn output(&self) -> Out {
        match (self.json, self.full_hashes) {
            (false, _) => Out::Lines,
            (true, false) => Out::Json,
            (true, true) => Out::FullJson,
        }
    }
}

/// How a report command prints: text lines, or the MCP tool's reply as one JSON line, its
/// hashes the shortest unambiguous prefixes (as the tool replies) or, with `--full-hashes`,
/// 64-hex (A1 T9).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Out {
    Lines,
    Json,
    FullJson,
}

fn usage(msg: &str) -> ExitCode {
    eprintln!("alang: {msg}");
    eprintln!("{USAGE}");
    ExitCode::from(USAGE_ERROR)
}

/// Parses the arguments after the subcommand. Flags may come in any order; `--` ends them.
fn parse(rest: &[String]) -> Result<Args, String> {
    let mut a = Args::default();
    let mut it = rest.iter();
    let mut flags = true;
    while let Some(arg) = it.next() {
        let mut value = |flag: &str| {
            it.next()
                .cloned()
                .ok_or_else(|| format!("`{flag}` needs a value"))
        };
        match arg.as_str() {
            "--" if flags => flags = false,
            "-h" | "--help" if flags => a.help = true,
            "--codebase" if flags => a.codebase = Some(value(arg)?.into()),
            s if flags && s.starts_with("--codebase=") => {
                a.codebase = Some(s["--codebase=".len()..].into())
            }
            "--main" if flags => a.main = Some(value(arg)?),
            "--docs" if flags => a.docs = true,
            "--exhaustive" if flags => a.exhaustive = true,
            "--prove" if flags => a.prove = true,
            "--real-clock" if flags => a.real_clock = true,
            "--allow-net" if flags => a.allow_net = true,
            "--allow-fs" if flags => a.allow_fs = true,
            "--json" if flags => a.json = true,
            "--full-hashes" if flags => a.full_hashes = true,
            "--namespace" if flags => a.namespace = Some(value(arg)?),
            "--include-libs" if flags => a.include_libs = true,
            "--kinds" if flags => a.kinds = Some(value(arg)?),
            "-o" if flags => a.out = Some(value(arg)?.into()),
            "--trials" if flags => {
                let v = value(arg)?;
                if v == "0" {
                    return Err("`--trials` needs a number of at least 1".to_string());
                }
                a.trials = Some(
                    v.parse()
                        .map_err(|_| format!("`--trials` needs a number, not `{v}`"))?,
                );
            }
            "--seed" if flags => a.seed = Some(value(arg)?),
            "--adequacy" if flags => a.adequacy = true,
            "--target" if flags => a.target = Some(value(arg)?),
            "--as" if flags => a.mount_as = Some(value(arg)?),
            "--dry-run" if flags => a.dry_run = true,
            "--at" if flags => a.at = Some(value(arg)?),
            "--force" if flags => a.force = true,
            "--keep" if flags => a.keep = true,
            "--name" if flags => a.name = Some(value(arg)?),
            "--version" if flags => a.version = Some(value(arg)?),
            "--replay" if flags => a.replay = Some(value(arg)?),
            "--implementation" if flags => a.implementation = Some(value(arg)?),
            "--break" if flags => a.breaks.push((value(arg)?, None)),
            "--when" if flags => {
                let w = value(arg)?;
                match a.breaks.last_mut() {
                    Some((_, when @ None)) => *when = Some(w),
                    Some((path, Some(_))) => {
                        return Err(format!("`--break {path}` takes one `--when`"));
                    }
                    None => return Err("`--when` needs a `--break <path>` before it".to_string()),
                }
            }
            "--max-steps" | "--timeout-ms" if flags => {
                let v = value(arg)?;
                if v == "0" {
                    return Err(format!("`{arg}` needs a number of at least 1"));
                }
                let n = Some(
                    v.parse()
                        .map_err(|_| format!("`{arg}` needs a number, not `{v}`"))?,
                );
                if arg == "--max-steps" {
                    a.max_steps = n;
                } else {
                    a.timeout_ms = n;
                }
            }
            s if flags && s.starts_with("--") => return Err(format!("unknown flag `{s}`")),
            _ => a.positional.push(arg.clone()),
        }
    }
    Ok(a)
}

fn print_diagnostics(ds: &[Diagnostic]) {
    write_diagnostics(ds, &mut std::io::stderr().lock());
}

/// Writes `ds` to `err` as `print_diagnostics` does: one JSON object a line.
fn write_diagnostics(ds: &[Diagnostic], err: &mut dyn Write) {
    for d in ds {
        let line = serde_json::to_string(d).unwrap_or_else(|_| {
            json!({ "code": "internal", "message": "cannot serialise a diagnostic" }).to_string()
        });
        let _ = writeln!(err, "{line}");
    }
}

/// Prints `ds` and returns the status for them: 101 if any is a fault, else 1.
fn fail(ds: &[Diagnostic]) -> ExitCode {
    print_diagnostics(ds);
    // An `eval.stale` note rides along with the errors (A1 T7): it is no fault itself.
    if ds
        .iter()
        .any(|d| (d.code.starts_with("eval.") && d.code != "eval.stale") || d.code == "splice.io")
    {
        ExitCode::from(FAULT)
    } else {
        ExitCode::from(ERROR)
    }
}

/// Opens a worker for a CLI command. The CLI's runs (`debug` goes through the MCP tools) reach
/// any host and use any path: only the server's are held to loopback and the image's
/// directory (N4 plan A3, F1 spec §7).
fn open(codebase: PathBuf) -> Result<Worker, ExitCode> {
    let opts = Options {
        allow_net: true,
        allow_fs: true,
        ..Default::default()
    };
    Worker::open_with(codebase, opts).map_err(|d| fail(&[d]))
}

/// Opens an existing codebase: `eval` and `build` never create one.
fn open_existing(codebase: PathBuf) -> Result<Worker, ExitCode> {
    if !codebase.is_file() {
        return Err(fail(&[Diagnostic::new(
            "cli.no_codebase",
            format!("there is no codebase file at `{}`", codebase.display()),
        )
        .hint(
            "create one with `alang define --codebase <file> <source-file>`",
        )]));
    }
    open(codebase)
}

fn absolute(p: &std::path::Path) -> Result<PathBuf, ExitCode> {
    std::path::absolute(p).map_err(|e| {
        fail(&[Diagnostic::new(
            "internal",
            format!("cannot resolve `{}`: {e}", p.display()),
        )])
    })
}

/// The status for `exit n`.
fn exit_status(n: i64) -> u8 {
    u8::try_from(n).unwrap_or(255)
}

/// Runs `f` on the worker and hands its typed result back to this thread. `call_blocking`
/// speaks `Reply` (JSON), so the value travels over a channel and the `Reply` is only `null`
/// or `f`'s diagnostics.
fn on_worker<T: Send + 'static>(
    w: &Worker,
    f: impl FnOnce(&mut State) -> Result<T, Vec<Diagnostic>> + Send + 'static,
) -> Result<T, ExitCode> {
    let (tx, rx) = std::sync::mpsc::sync_channel(1);
    let r: Reply = w.call_blocking(move |st| {
        // The receiver lives until `recv` below, so this send cannot fail.
        let _ = tx.send(f(st)?);
        Ok(Value::Null)
    });
    r.map_err(|ds| fail(&ds))?;
    rx.recv().map_err(|_| {
        fail(&[Diagnostic::new(
            "internal",
            "the worker finished without a result",
        )])
    })
}

/// A command that prints a report: runs `f` on the worker, then prints the report's JSON as
/// one line under `--json` (its hashes shortened there, as the MCP tool's are, unless
/// `--full-hashes`), or else its text lines.
fn report_command<R: 'static>(
    w: Worker,
    out: Out,
    f: impl FnOnce(&mut State) -> Result<R, Vec<Diagnostic>> + Send + 'static,
    to_json: fn(&R) -> Value,
    to_lines: fn(&R) -> Vec<String>,
) -> Result<ExitCode, ExitCode> {
    let printed = on_worker(&w, move |st| {
        let r = f(st)?;
        Ok(match out {
            Out::Lines => to_lines(&r),
            Out::Json | Out::FullJson => {
                let mut v = to_json(&r);
                if out == Out::Json {
                    tools::shorten_hashes(&st.cb, &mut v);
                }
                vec![v.to_string()]
            }
        })
    })?;
    for l in printed {
        println!("{l}");
    }
    Ok(ExitCode::SUCCESS)
}

fn define(codebase: PathBuf, file: &str, out: Out, dry_run: bool) -> Result<ExitCode, ExitCode> {
    // A dry run keeps nothing, so it never creates a codebase: it opens an existing one first,
    // as `update` does, so a missing one never waits on stdin. Otherwise read before opening:
    // `open` creates the codebase, so an unreadable file leaves none.
    let (w, source) = if dry_run {
        let w = open_existing(codebase)?;
        (w, read_text(file)?)
    } else {
        let source = read_text(file)?;
        (open(codebase)?, source)
    };
    report_command(
        w,
        out,
        move |st| {
            tools::define_report(
                st,
                DefineParams {
                    source,
                    dry_run,
                    full_hashes: None,
                },
            )
        },
        tools::define_json,
        render::define_lines,
    )
}

fn update(
    codebase: PathBuf,
    name: String,
    file: &str,
    out: Out,
    dry_run: bool,
) -> Result<ExitCode, ExitCode> {
    // Opened before the text is read, so a missing codebase never waits on stdin.
    let w = open_existing(codebase)?;
    let source = read_text(file)?;
    report_command(
        w,
        out,
        move |st| {
            tools::update_report(
                st,
                UpdateParams {
                    name,
                    source,
                    dry_run,
                    full_hashes: None,
                },
            )
        },
        tools::update_json,
        render::update_lines,
    )
}

/// `alang fill`: fills a typed hole (TH1), printing what `update` prints.
fn fill(
    codebase: PathBuf,
    name: String,
    hole: String,
    file: &str,
    out: Out,
    dry_run: bool,
) -> Result<ExitCode, ExitCode> {
    // Opened before the text is read, as in `update`.
    let w = open_existing(codebase)?;
    let source = read_text(file)?;
    report_command(
        w,
        out,
        move |st| {
            tools::fill_report(
                st,
                FillParams {
                    name,
                    hole,
                    source,
                    dry_run,
                    full_hashes: None,
                },
            )
        },
        tools::update_json,
        render::update_lines,
    )
}

/// `alang patch`: replaces the expression at a node path through `tools::patch_report`,
/// printing what `update` prints (W1b, C6).
fn patch(
    codebase: PathBuf,
    name: String,
    path: String,
    file: &str,
    at: Option<String>,
    out: Out,
    dry_run: bool,
) -> Result<ExitCode, ExitCode> {
    // Opened before the text is read, as in `update`.
    let w = open_existing(codebase)?;
    let source = read_text(file)?;
    report_command(
        w,
        out,
        move |st| {
            tools::patch_report(
                st,
                PatchParams {
                    name,
                    path,
                    source,
                    at,
                    dry_run,
                    full_hashes: None,
                },
            )
        },
        tools::update_json,
        render::update_lines,
    )
}

fn eval(
    codebase: PathBuf,
    expr: String,
    seed: Option<String>,
    real_clock: bool,
) -> Result<ExitCode, ExitCode> {
    let seed = match seed {
        None => 0,
        Some(s) => s
            .parse()
            .map_err(|_| usage(&format!("`--seed` needs a non-negative integer, not `{s}`")))?,
    };
    let config = Config {
        seed,
        real_clock,
        max_steps: alang_mcp::tools::MAX_STEPS,
        ..Config::default()
    };
    let w = open_existing(codebase)?;
    let r: Reply = w.call_blocking(move |st| {
        let mut io = ProcessIo { args: Vec::new() };
        let prepared = prepare_eval(&st.cb, &expr, &config, &mut st.cache)?;
        // Code in todo runs as stored: say so on stderr (A1 T7); the status is unchanged.
        let stale = tools::stale_notes(
            &st.cb.stale_reached(prepared.def()).map_err(|d| vec![d])?,
            "ran",
        );
        let e = match prepared.run(Some(&mut io)) {
            Ok(e) => e,
            Err(f) => {
                let mut ds = f.locate(&st.cb);
                ds.extend(stale);
                return Err(ds);
            }
        };
        print_diagnostics(&stale);
        let mut out = json!({ "type": e.type_text });
        match e.outcome {
            EvalOutcome::Value(v) => out["value"] = json!(v),
            EvalOutcome::Exited(n) => out["exit_code"] = json!(n),
        }
        Ok(out)
    });
    let v = r.map_err(|ds| fail(&ds))?;
    if let Some(n) = v["exit_code"].as_i64() {
        let _ = std::io::stdout().flush();
        return Ok(ExitCode::from(exit_status(n)));
    }
    println!(
        "{} : {}",
        v["value"].as_str().unwrap_or_default(),
        v["type"].as_str().unwrap_or_default()
    );
    Ok(ExitCode::SUCCESS)
}

/// The `--seed` value: absent (derived), `random`, or a number.
fn seed_of(seed: Option<&str>) -> Result<alang_check::Seed, ExitCode> {
    use alang_check::Seed;
    match seed {
        None => Ok(Seed::Derived),
        Some("random") => Ok(Seed::Random),
        Some(s) => Ok(Seed::Fixed(s.parse().map_err(|_| {
            usage(&format!("`--seed` needs a number or `random`, not `{s}`"))
        })?)),
    }
}

fn check(
    codebase: PathBuf,
    name: Option<String>,
    trials: Option<u32>,
    seed: Option<String>,
    exhaustive: bool,
    prove: bool,
) -> Result<ExitCode, ExitCode> {
    use alang_check::{CheckConfig, Scope, Status};
    let mut cfg = CheckConfig {
        // Deepening runs until the time is up, so an exhaustive check gets MCP's 30 s, not 10 min.
        time: std::time::Duration::from_secs(if exhaustive { 30 } else { 600 }),
        exhaustive,
        prove: prove.then(alang_check::ProveConfig::default),
        ..CheckConfig::default()
    };
    if let Some(n) = trials {
        cfg.trials = n.max(1);
    }
    cfg.seed = seed_of(seed.as_deref())?;
    let scope = name.map_or(Scope::All, Scope::Named);
    let w = open_existing(codebase)?;
    let r: Reply = w.call_blocking(move |st| {
        // `ALANG_CHECK_TIME_MS` overrides the budget (see `State::check_time`).
        let cfg = CheckConfig {
            time: st.check_budget(cfg.time),
            ..cfg
        };
        let report = alang_check::check_report(&mut st.cb, &scope, &cfg).map_err(|d| vec![d])?;
        let rs = &report.results;
        let failed = rs.iter().any(|r| r.status != Status::Passed);
        let mut lines: Vec<String> = rs.iter().map(render::check_line).collect();
        // V6 A20: callers whose call-site precondition checks could not run.
        lines.extend(report.unchecked_callers.iter().map(|u| {
            format!(
                "note check.preconditions_unchecked: `{}` ({})",
                u.caller, u.reason
            )
        }));
        Ok(json!({ "lines": lines, "failed": failed }))
    });
    let v = r.map_err(|ds| fail(&ds))?;
    for line in v["lines"].as_array().into_iter().flatten() {
        println!("{}", line.as_str().unwrap_or_default());
    }
    Ok(if v["failed"].as_bool().unwrap_or(false) {
        ExitCode::from(ERROR)
    } else {
        ExitCode::SUCCESS
    })
}

fn lock(codebase: PathBuf, name: String, on: bool) -> Result<ExitCode, ExitCode> {
    let w = open_existing(codebase)?;
    let r: Reply = w.call_blocking(move |st| {
        let lines: Vec<String> = if on {
            st.cb
                .lock(&name)
                .map_err(|d| vec![d])?
                .iter()
                .map(|l| {
                    format!(
                        "locked {} {} at {}",
                        l.kind.as_str(),
                        l.name,
                        l.at.hash.short()
                    )
                })
                .collect()
        } else {
            let gone = st.cb.unlock(&name).map_err(|d| vec![d])?;
            if gone.is_empty() {
                vec![format!("nothing under `{name}` was locked")]
            } else {
                gone.iter().map(|n| format!("unlocked {n}")).collect()
            }
        };
        Ok(json!(lines))
    });
    let v = r.map_err(|ds| fail(&ds))?;
    for line in v.as_array().into_iter().flatten() {
        println!("{}", line.as_str().unwrap_or_default());
    }
    Ok(ExitCode::SUCCESS)
}

fn locks(codebase: PathBuf) -> Result<ExitCode, ExitCode> {
    let w = open_existing(codebase)?;
    let r: Reply = w.call_blocking(move |st| {
        let ls = st.cb.locks().map_err(|d| vec![d])?;
        Ok(json!(
            ls.iter()
                .map(|l| format!(
                    "{} {} {} {}",
                    l.kind.as_str(),
                    l.name,
                    l.state.as_str(),
                    l.locked_at
                ))
                .collect::<Vec<_>>()
        ))
    });
    let v = r.map_err(|ds| fail(&ds))?;
    for line in v.as_array().into_iter().flatten() {
        println!("{}", line.as_str().unwrap_or_default());
    }
    Ok(ExitCode::SUCCESS)
}

fn assumptions(codebase: PathBuf) -> Result<ExitCode, ExitCode> {
    let w = open_existing(codebase)?;
    let r: Reply = w.call_blocking(move |st| {
        let rows = st.cb.assumptions().map_err(|d| vec![d])?;
        Ok(json!(
            rows.iter()
                .map(|a| {
                    let mut line =
                        format!("{}\t{}", a.name, if a.stale { "stale" } else { "current" });
                    if let Some(l) = a.lock {
                        line.push('\t');
                        line.push_str(l.as_str());
                    }
                    line
                })
                .collect::<Vec<_>>()
        ))
    });
    let v = r.map_err(|ds| fail(&ds))?;
    for line in v.as_array().into_iter().flatten() {
        println!("{}", line.as_str().unwrap_or_default());
    }
    Ok(ExitCode::SUCCESS)
}

fn adequacy(
    codebase: PathBuf,
    name: String,
    target: Option<String>,
    trials: Option<u32>,
    seed: Option<String>,
) -> Result<ExitCode, ExitCode> {
    let seed = seed_of(seed.as_deref())?;
    let w = open_existing(codebase)?;
    let r: Reply = w.call_blocking(move |st| {
        let mut cfg = alang_check::adequacy::AdequacyConfig {
            time: std::time::Duration::from_secs(600),
            ..Default::default()
        };
        if let Some(n) = trials {
            cfg.check.trials = n.max(1);
        }
        cfg.check.seed = seed;
        // `ALANG_CHECK_TIME_MS` overrides the budget, as for `check`.
        cfg.time = st.check_budget(cfg.time);
        let a = alang_check::adequacy::adequacy(&mut st.cb, &name, target.as_deref(), &cfg)
            .map_err(|d| vec![d])?;
        let total = a.run + a.dropped + a.unrun + a.capped;
        let mut lines = if total == 0 {
            vec![format!("{}: no mutants to run (nothing to mutate)", a.name)]
        } else {
            vec![format!(
                "{}: {}/{} mutants killed ({} not run, {} capped, {} dropped)",
                a.name, a.killed, a.run, a.unrun, a.capped, a.dropped
            )]
        };
        use alang_check::adequacy::{
            NO_MUTANTS_RAN, STUCK_IN_TODO, STUCK_IN_TODO_HINT, no_mutants_ran,
        };
        if let Some(w) = no_mutants_ran(&a)
            && total > 0
        {
            lines.push(format!("warning {NO_MUTANTS_RAN}: {w}"));
        }
        // Coded like the MCP reply's `stuck_in_todo` field. Mutants that did not apply are
        // the normal case (they do not type-check) and are only counted in `dropped`.
        if a.stuck_in_todo > 0 {
            lines.push(format!(
                "note {STUCK_IN_TODO}: {} of the dropped mutants stayed in todo; hint: {STUCK_IN_TODO_HINT}",
                a.stuck_in_todo
            ));
        }
        for s in &a.survived {
            lines.push(format!("survived {} at {}:", s.operator, s.path));
            lines.extend(s.diff.lines().map(|l| format!("  {l}")));
        }
        let failed = !a.survived.is_empty() || a.unrun > 0 || (a.run == 0 && total > 0);
        Ok(json!({ "lines": lines, "failed": failed }))
    });
    let v = r.map_err(|ds| fail(&ds))?;
    for line in v["lines"].as_array().into_iter().flatten() {
        println!("{}", line.as_str().unwrap_or_default());
    }
    Ok(if v["failed"].as_bool().unwrap_or(false) {
        ExitCode::from(ERROR)
    } else {
        ExitCode::SUCCESS
    })
}

/// The text of `file`, or of stdin when it is `-`.
fn read_text(file: &str) -> Result<String, ExitCode> {
    let r = if file == "-" {
        std::io::read_to_string(std::io::stdin())
    } else {
        std::fs::read_to_string(file)
    };
    r.map_err(|e| {
        fail(&[Diagnostic::new(
            "cli.read",
            format!("cannot read `{file}`: {e}"),
        )])
    })
}

fn parse_id(s: &str) -> Result<u32, ExitCode> {
    s.strip_prefix('#')
        .unwrap_or(s)
        .parse()
        .map_err(|_| usage(&format!("`{s}` is not a note id")))
}

fn notes(codebase: PathBuf, name: String) -> Result<ExitCode, ExitCode> {
    let w = open_existing(codebase)?;
    let r: Reply = w.call_blocking(move |st| {
        let (full, ns) = st.cb.notes_named(&name).map_err(|d| vec![d])?;
        let body = tree::render_notes(&ns);
        Ok(json!(if full == name {
            body
        } else {
            format!("{full}\n{body}")
        }))
    });
    let v = r.map_err(|ds| fail(&ds))?;
    print!("{}", v.as_str().unwrap_or_default());
    Ok(ExitCode::SUCCESS)
}

enum Op {
    Add(String),
    Edit(u32, String),
    Rm(u32),
}

/// `note add|edit|rm`: `args` are the positionals after the subcommand.
fn note(codebase: PathBuf, sub: &str, args: &[String]) -> Result<ExitCode, ExitCode> {
    let want = match sub {
        "add" | "rm" => 2,
        "edit" => 3,
        other => return Err(usage(&format!("unknown `note` subcommand `{other}`"))),
    };
    if args.len() != want {
        return Err(usage(&format!(
            "`note {sub}` takes {want} argument(s), got {}",
            args.len()
        )));
    }
    let name = args[0].clone();
    // Argument checks first; the codebase is opened before any text is read, so a missing
    // codebase never waits on stdin.
    let id = match sub {
        "edit" | "rm" => Some(parse_id(&args[1])?),
        _ => None,
    };
    let w = open_existing(codebase)?;
    let op = match (sub, id) {
        ("add", _) => Op::Add(read_text(&args[1])?),
        ("edit", Some(id)) => Op::Edit(id, read_text(&args[2])?),
        (_, Some(id)) => Op::Rm(id),
        _ => unreachable!("`edit` and `rm` have an id"),
    };
    let r: Reply = w.call_blocking(move |st| {
        let one = |d| vec![d];
        match op {
            Op::Add(t) => Ok(json!(format!(
                "#{}",
                st.cb.note_add(&name, &t).map_err(one)?
            ))),
            Op::Edit(id, t) => st
                .cb
                .note_edit(&name, id, &t)
                .map(|()| json!(null))
                .map_err(one),
            Op::Rm(id) => st
                .cb
                .note_delete(&name, id)
                .map(|()| json!(null))
                .map_err(one),
        }
    });
    let v = r.map_err(|ds| fail(&ds))?;
    if let Some(s) = v.as_str() {
        println!("{s}");
    }
    Ok(ExitCode::SUCCESS)
}

fn view(codebase: PathBuf, name: String, out: Out) -> Result<ExitCode, ExitCode> {
    report_command(
        open_existing(codebase)?,
        out,
        move |st| {
            tools::view_report(
                st,
                NameParams {
                    name,
                    full_hashes: None,
                },
            )
        },
        tools::view_json,
        render::view_lines,
    )
}

/// `alang context`: one name's surroundings without its source, as the MCP tool gives them
/// (W1a §2).
fn context(codebase: PathBuf, name: String, out: Out) -> Result<ExitCode, ExitCode> {
    report_command(
        open_existing(codebase)?,
        out,
        move |st| {
            tools::context_report(
                st,
                NameParams {
                    name,
                    full_hashes: None,
                },
            )
        },
        tools::context_json,
        render::context_lines,
    )
}

/// `--kinds a,b` as the tools' `kinds` (a usage error names the values).
fn kinds(a: &Args) -> Result<Option<Vec<tools::ListKind>>, ExitCode> {
    let Some(s) = &a.kinds else { return Ok(None) };
    let words: Vec<&str> = s
        .split(',')
        .map(str::trim)
        .filter(|w| !w.is_empty())
        .collect();
    if words.is_empty() {
        return Err(usage(
            "`--kinds` needs at least one of term, data, effect, spec, law, assumption, internal (comma-separated)",
        ));
    }
    serde_json::from_value(serde_json::json!(words))
        .map(Some)
        .map_err(|_| {
            usage("`--kinds` takes term, data, effect, spec, law, assumption, internal (comma-separated)")
        })
}

fn ls(codebase: PathBuf, prefix: Option<String>, a: &Args) -> Result<ExitCode, ExitCode> {
    let p = LsParams {
        prefix,
        namespace: a.namespace.clone(),
        include_libs: a.include_libs,
        kinds: kinds(a)?,
        full_hashes: None,
    };
    report_command(
        open_existing(codebase)?,
        a.output(),
        move |st| tools::ls_report(st, p),
        tools::ls_json,
        render::ls_lines,
    )
}

fn typeof_(codebase: PathBuf, expr: String, out: Out) -> Result<ExitCode, ExitCode> {
    report_command(
        open_existing(codebase)?,
        out,
        move |st| {
            let t = tools::type_of_report(st, TypeofParams { expr })?;
            // Plain output carries the stale notes on stderr; `--json` has them in `notes`.
            if out == Out::Lines {
                print_diagnostics(&t.notes);
            }
            Ok(t)
        },
        tools::type_of_json,
        |t| vec![t.ty.clone()],
    )
}

fn find(codebase: PathBuf, pattern: String, a: &Args) -> Result<ExitCode, ExitCode> {
    let p = FindParams {
        pattern,
        docs: a.docs,
        namespace: a.namespace.clone(),
        include_libs: a.include_libs,
        kinds: kinds(a)?,
        full_hashes: None,
    };
    report_command(
        open_existing(codebase)?,
        a.output(),
        move |st| tools::find_report(st, p),
        tools::find_json,
        render::find_lines,
    )
}

/// Gathers what `export` writes of `cb` (see `tree::Snapshot::of`).
fn snapshot(cb: &alang_store::Codebase) -> Result<tree::Snapshot, ExitCode> {
    tree::Snapshot::of(cb).map_err(|ds| fail(&ds))
}

fn no_codebase(codebase: &Path) -> ExitCode {
    fail(&[Diagnostic::new(
        "cli.no_codebase",
        format!("there is no codebase file at `{}`", codebase.display()),
    )])
}

fn export(codebase: PathBuf, dir: PathBuf) -> Result<ExitCode, ExitCode> {
    if !codebase.is_file() {
        return Err(no_codebase(&codebase));
    }
    let cb = alang_store::Codebase::open(&codebase).map_err(|d| fail(&[d]))?;
    // Before anything is written: import would refuse a name a later built-in shadows.
    cb.refuse_shadowed_library_names(None, "export the image")
        .map_err(|d| fail(&[d]))?;
    let snap = snapshot(&cb)?;
    drop(cb);
    snap.write(&dir).map_err(|ds| fail(&ds))?;
    println!("exported {} names to {}", snap.sources.len(), dir.display());
    Ok(ExitCode::SUCCESS)
}

/// `import.codebase_exists` if `codebase` exists: import and migrate only create new files.
fn refuse_existing(codebase: &Path) -> Result<(), ExitCode> {
    if codebase.exists() {
        return Err(fail(&[Diagnostic::new(
            "import.codebase_exists",
            format!("`{}` already exists", codebase.display()),
        )
        .hint("import into a new file; move or remove the old one first")]));
    }
    Ok(())
}

fn io_error(code: &str, what: String, e: std::io::Error) -> ExitCode {
    fail(&[Diagnostic::new(code, format!("{what}: {e}"))])
}

/// Moves the finished file `tmp` to `codebase`, never replacing a file that appeared there in
/// the meantime: a hard link fails if the target exists. Where hard links are unsupported, it
/// checks again and renames.
fn link_into_place(tmp: &Path, codebase: &Path) -> Result<(), ExitCode> {
    match std::fs::hard_link(tmp, codebase) {
        Ok(()) => {
            let _ = std::fs::remove_file(tmp);
            Ok(())
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            let _ = std::fs::remove_file(tmp);
            refuse_existing(codebase)
        }
        Err(_) => {
            let r = refuse_existing(codebase).and_then(|()| {
                std::fs::rename(tmp, codebase).map_err(|e| {
                    io_error(
                        "import.io",
                        format!("cannot create `{}`", codebase.display()),
                        e,
                    )
                })
            });
            if r.is_err() {
                let _ = std::fs::remove_file(tmp);
            }
            r
        }
    }
}

/// Builds the codebase file `codebase` from the export tree at `dir`, through a temporary file
/// next to it (claimed, never replaced) that is moved into place only when everything is in.
fn import_into(
    codebase: &Path,
    dir: &Path,
    opts: tree::ImportOptions,
) -> Result<Vec<alang_store::Item>, ExitCode> {
    // A word reserved since an old image stored it as a whole name (`(def handle 1)` or a local
    // binder `handle`; `geo.handle` exports in full) can only be renamed by the alang that made
    // that image.
    let migrating = opts.migration.is_some();
    let hinted = |mut ds: Vec<Diagnostic>| {
        if migrating {
            for d in ds.iter_mut().filter(|d| d.code == "parse.reserved_word") {
                d.hint = Some(alang_store::OLDER_ALANG_HINT.into());
            }
        }
        fail(&ds)
    };
    let sources = tree::read_tree(dir).map_err(hinted)?;
    let notes = tree::read_notes(dir, &sources).map_err(|ds| fail(&ds))?;
    let locks = tree::read_locks(dir).map_err(|ds| fail(&ds))?;
    let mounts = tree::read_mounts(dir).map_err(|ds| fail(&ds))?;
    let base = codebase
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| "codebase".into());
    let tmp = codebase.with_file_name(format!("{base}.tmp-{}", std::process::id()));
    // An empty file opens as a new image.
    std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp)
        .map_err(|e| {
            io_error(
                "import.io",
                format!("cannot create the temporary file `{}`", tmp.display()),
                e,
            )
        })?;
    let items =
        tree::define_into(&tmp, dir, mounts, sources, notes, locks, opts).map_err(|ds| {
            let _ = std::fs::remove_file(&tmp);
            hinted(ds)
        })?;
    link_into_place(&tmp, codebase)?;
    Ok(items)
}

/// Prints one `todo KIND NAME: REASON` line per entry in `codebase`'s todo.
fn print_todo(codebase: &Path) -> Result<(), ExitCode> {
    let cb = alang_store::Codebase::open(codebase).map_err(|d| fail(&[d]))?;
    for t in cb.todo().map_err(|d| fail(&[d]))? {
        for l in render::todo_lines(&t) {
            println!("{l}");
        }
    }
    Ok(())
}

fn import(codebase: PathBuf, dir: PathBuf) -> Result<ExitCode, ExitCode> {
    refuse_existing(&codebase)?;
    let items = import_into(&codebase, &dir, tree::ImportOptions::default())?;
    for i in &items {
        println!("{}", render::item_line(i));
    }
    print_todo(&codebase)?;
    Ok(ExitCode::SUCCESS)
}

/// The notes in `b` (mounted at `mount`) and its dependencies that were fresh when packed, by
/// full name.
fn fresh_bundle_notes(b: &alang_store::Bundle, mount: &str, out: &mut Vec<(Kind, String, u32)>) {
    for set in &b.notes {
        let name = alang_syntax::qualify(mount, &set.name);
        out.extend(
            set.notes
                .iter()
                .filter(|n| !n.stale)
                .map(|n| (set.kind, name.clone(), n.id)),
        );
    }
    for (key, dep) in &b.deps {
        fresh_bundle_notes(dep, &format!("{mount}.lib.{key}"), out);
    }
}

/// `alang migrate OLD NEW`: copies an image into a new file in the current format (spec §6,
/// plan A15), by export and import. An image from before S1 (format 4 or older) is refused by
/// `open_legacy` with `store.needs_rewrite`, before anything is written. OLD is opened read-only
/// and left untouched. Fresh locks and notes stay fresh; libraries keep their recorded sources;
/// an image without std gains the builtin std (the import installs it at `lib.std`).
fn migrate(old: PathBuf, new: PathBuf) -> Result<ExitCode, ExitCode> {
    if !old.is_file() {
        return Err(no_codebase(&old));
    }
    refuse_existing(&new)?;
    let cb = alang_store::Codebase::open_legacy(&old).map_err(|d| fail(&[d]))?;
    // Before anything is written: the import would refuse these names, and nothing renames them.
    cb.refuse_late_builtins().map_err(|d| fail(&[d]))?;
    cb.refuse_late_keywords().map_err(|d| fail(&[d]))?;
    // Export's hint says to rename and try again, but only the alang that made OLD can.
    let snap = tree::Snapshot::of(&cb).map_err(|mut ds| {
        for d in ds.iter_mut().filter(|d| d.code == "export.unprintable") {
            d.hint = Some(alang_store::UNPRINTABLE_MIGRATE_HINT.into());
        }
        fail(&ds)
    })?;
    drop(cb);
    let mut m = tree::Migration::default();
    for (mount, b) in &snap.bundles {
        if let Some(l) = snap.libs.iter().find(|l| &l.mount == mount) {
            m.lib_sources.insert(mount.clone(), l.source.clone());
        }
        fresh_bundle_notes(b, mount, &mut m.fresh_notes);
    }
    m.fresh_locks = snap
        .locks
        .iter()
        .filter(|l| l.state == alang_store::LockState::Locked)
        .map(|l| (l.kind, l.name.clone()))
        .collect();
    for set in &snap.notes {
        m.fresh_notes.extend(
            set.notes
                .iter()
                .filter(|n| !n.stale)
                .map(|n| (set.kind, set.name.clone(), n.id)),
        );
    }
    let base = new
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| "codebase".into());
    // The work directory is claimed, so a directory that is not ours is never removed.
    let dir = new.with_file_name(format!("{base}.migrate"));
    std::fs::create_dir(&dir).map_err(|e| {
        io_error(
            "export.io",
            format!(
                "cannot create the work directory `{}` (remove it if no migration is running)",
                dir.display()
            ),
            e,
        )
    })?;
    let imported = snap
        .write(&dir)
        .map_err(|ds| fail(&ds))
        .and_then(|()| import_into(&new, &dir, tree::ImportOptions { migration: Some(m) }));
    let _ = std::fs::remove_dir_all(&dir);
    imported?;
    println!(
        "migrated {} names ({} libraries) from {} to {}",
        snap.sources.len(),
        snap.bundles.len(),
        old.display(),
        new.display()
    );
    print_todo(&new)?;
    Ok(ExitCode::SUCCESS)
}

fn build(codebase: PathBuf, main: String, out: PathBuf) -> Result<ExitCode, ExitCode> {
    let out = absolute(&out)?;
    let w = open_existing(codebase)?;
    let r: Reply = w.call_blocking(move |st| {
        alang_mcp::tools::check_output(&st.path, &out)?;
        let built = alang_llvm::build_with(&st.cb, &main, &out, &mut st.cache)?;
        Ok(json!(built.binary.to_string_lossy()))
    });
    let v = r.map_err(|ds| fail(&ds))?;
    println!("{}", v.as_str().unwrap_or_default());
    Ok(ExitCode::SUCCESS)
}

/// The bundle a `lib install` or `lib upgrade` argument names, and the source its `libs` row
/// records: `builtin` (the embedded std), or a bundle directory relative to the current
/// directory, recorded as an absolute path.
fn bundle_arg(arg: &str) -> Result<(alang_store::Bundle, String), ExitCode> {
    let cwd = std::env::current_dir().map_err(|e| {
        fail(&[Diagnostic::new(
            "internal",
            format!("cannot read the current directory: {e}"),
        )])
    })?;
    alang_mcp::stdlib::bundle_arg(arg, &cwd).map_err(|ds| fail(&ds))
}

/// How many sources `b` holds, its dependencies' included.
fn bundle_size(b: &alang_store::Bundle) -> usize {
    b.sources.len() + b.deps.iter().map(|(_, d)| bundle_size(d)).sum::<usize>()
}

/// `lib install|upgrade|remove|ls|pack|unmount`: `args` are the positionals after the
/// subcommand.
fn lib(codebase: PathBuf, sub: &str, args: &[String], a: &Args) -> Result<ExitCode, ExitCode> {
    let want = match sub {
        "ls" => 0,
        "install" | "remove" | "unmount" => 1,
        "upgrade" | "pack" => 2,
        other => return Err(usage(&format!("unknown `lib` subcommand `{other}`"))),
    };
    if args.len() != want {
        return Err(usage(&format!(
            "`lib {sub}` takes {want} argument(s), got {}",
            args.len()
        )));
    }
    for (given, flag, on) in [
        (a.mount_as.is_some(), "--as", "install"),
        (a.dry_run, "--dry-run", "upgrade"),
        (a.force, "--force", "remove"),
        (a.keep, "--keep", "unmount"),
        (a.name.is_some(), "--name", "pack"),
        (a.version.is_some(), "--version", "pack"),
    ] {
        if given && sub != on {
            return Err(usage(&format!("only `lib {on}` takes `{flag}`")));
        }
    }
    if sub == "unmount" && !a.keep {
        return Err(usage(
            "`lib unmount` needs `--keep` (it keeps the names as editable code)",
        ));
    }
    let out = if sub == "pack" {
        Some(absolute(Path::new(&args[1]))?)
    } else {
        None
    };
    let w = open_existing(codebase)?;
    let bundle = match sub {
        "install" => Some(bundle_arg(&args[0])?),
        "upgrade" => Some(bundle_arg(&args[1])?),
        _ => None,
    };
    let (sub, args) = (sub.to_string(), args.to_vec());
    let (mount_as, dry_run, force) = (a.mount_as.clone(), a.dry_run, a.force);
    let full_hashes = a.full_hashes;
    let (name, version) = (a.name.clone(), a.version.clone());
    let r: Reply = w.call_blocking(move |st| {
        let one = |d| vec![d];
        let lines: Vec<String> = match (sub.as_str(), bundle) {
            ("install", Some((b, source))) => {
                let i = st.cb.install_report(&b, mount_as.as_deref(), &source)?;
                st.changed();
                let mut lines: Vec<String> = i
                    .rows
                    .iter()
                    .map(|l| format!("{} {} {}", l.mount, l.name, l.version))
                    .collect();
                lines.extend(
                    i.cleared
                        .iter()
                        .map(|(k, n)| format!("cleared {} {n}", k.as_str())),
                );
                lines.extend(
                    i.todo
                        .iter()
                        .map(|t| format!("{} {}: {}", t.kind.as_str(), t.name, t.reason)),
                );
                lines
            }
            ("upgrade", Some((b, source))) => {
                let u = st.cb.upgrade(&args[0], &b, &source, dry_run)?;
                if !dry_run {
                    st.changed();
                }
                // Short hashes, as the `lib_upgrade` tool gives them (A1 T9).
                let mut v = alang_mcp::tools::upgrade_json(&u);
                if !full_hashes {
                    tools::shorten_hashes(&st.cb, &mut v);
                }
                vec![v.to_string()]
            }
            ("remove", _) => {
                let r = st.cb.remove_lib(&args[0], force)?;
                st.changed();
                let mut lines = vec![format!("removed {} names", r.names)];
                lines.extend(
                    r.todo
                        .iter()
                        .map(|t| format!("{} {}: {}", t.kind.as_str(), t.name, t.reason)),
                );
                lines
            }
            ("ls", _) => st
                .cb
                .libs()
                .map_err(one)?
                .iter()
                .map(|l| {
                    format!(
                        "{} {} {} {} {}",
                        l.mount, l.name, l.version, l.state, l.source
                    )
                })
                .collect(),
            ("pack", _) => {
                let out = out.expect("`pack` has an output directory");
                st.cb
                    .refuse_shadowed_library_names(Some(&args[0]), "pack again")
                    .map_err(one)?;
                let b = st.cb.pack(&args[0], name.as_deref(), version.as_deref())?;
                tree::write_bundle(&b, &out)?;
                vec![format!(
                    "packed {} ({} names) to {}",
                    args[0],
                    bundle_size(&b),
                    out.display()
                )]
            }
            ("unmount", _) => {
                st.cb.unmount(&args[0]).map_err(one)?;
                st.changed();
                vec![format!("unmounted {}", args[0])]
            }
            _ => unreachable!("subcommands are checked above"),
        };
        Ok(json!(lines))
    });
    let v = r.map_err(|ds| fail(&ds))?;
    for line in v.as_array().into_iter().flatten() {
        println!("{}", line.as_str().unwrap_or_default());
    }
    Ok(ExitCode::SUCCESS)
}

fn serve(codebase: PathBuf, allow_net: bool, allow_fs: bool) -> Result<ExitCode, ExitCode> {
    // Opened here, not in the server, so a refusal keeps its code and hint.
    let opts = Options {
        allow_net,
        allow_fs,
        ..Default::default()
    };
    let worker = Worker::open_with(codebase, opts).map_err(|d| fail(&[d]))?;
    let rt = tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()
        .map_err(|e| {
            fail(&[Diagnostic::new(
                "internal",
                format!("cannot start the runtime: {e}"),
            )])
        })?;
    rt.block_on(alang_mcp::serve_worker(worker)).map_err(|e| {
        fail(&[Diagnostic::new(
            "internal",
            format!("the server stopped: {e}"),
        )])
    })?;
    Ok(ExitCode::SUCCESS)
}

fn run(argv: &[String]) -> Result<ExitCode, ExitCode> {
    let Some((cmd, rest)) = argv.split_first() else {
        return Err(usage("missing a command"));
    };
    if matches!(cmd.as_str(), "-h" | "--help") {
        println!("{USAGE}");
        return Ok(ExitCode::SUCCESS);
    }
    if cmd == "guide" {
        if !rest.is_empty() {
            return Err(usage("`guide` takes no arguments"));
        }
        println!("{}", alang_mcp::INSTRUCTIONS);
        return Ok(ExitCode::SUCCESS);
    }
    let a = parse(rest).map_err(|m| usage(&m))?;
    if a.help {
        println!("{USAGE}");
        return Ok(ExitCode::SUCCESS);
    }
    if a.docs && cmd.as_str() != "find" {
        return Err(usage("only `find` takes `--docs`"));
    }
    if (a.adequacy || a.target.is_some()) && cmd.as_str() != "check" {
        return Err(usage("only `check` takes `--adequacy` and `--target`"));
    }
    if a.target.is_some() && !a.adequacy {
        return Err(usage("`--target` needs `--adequacy`"));
    }
    if a.exhaustive && cmd.as_str() != "check" {
        return Err(usage("only `check` takes `--exhaustive`"));
    }
    if a.exhaustive && a.adequacy {
        return Err(usage("`--exhaustive` does not apply to `--adequacy`"));
    }
    if a.prove && cmd.as_str() != "check" {
        return Err(usage("only `check` takes `--prove`"));
    }
    if a.prove && a.adequacy {
        return Err(usage("`--prove` does not apply to `--adequacy`"));
    }
    if (a.mount_as.is_some() || a.force || a.keep || a.name.is_some() || a.version.is_some())
        && cmd.as_str() != "lib"
    {
        return Err(usage(
            "only `lib` takes `--as`, `--force`, `--keep`, `--name` and `--version`",
        ));
    }
    if a.dry_run && !matches!(cmd.as_str(), "define" | "update" | "fill" | "patch" | "lib") {
        return Err(usage(
            "only `define`, `update`, `fill`, `patch` and `lib upgrade` take `--dry-run`",
        ));
    }
    if a.at.is_some() && cmd != "patch" {
        return Err(usage("only `patch` takes `--at`"));
    }
    if (a.replay.is_some()
        || a.implementation.is_some()
        || a.max_steps.is_some()
        || a.timeout_ms.is_some()
        || !a.breaks.is_empty())
        && cmd.as_str() != "debug"
    {
        return Err(usage(
            "only `debug` takes `--replay`, `--implementation`, `--max-steps`, `--timeout-ms`, \
             `--break` and `--when`",
        ));
    }
    if a.real_clock && cmd != "eval" {
        return Err(usage("only `eval` takes `--real-clock`"));
    }
    if a.allow_net && cmd != "serve" {
        return Err(usage("only `serve` takes `--allow-net`"));
    }
    if a.allow_fs && cmd != "serve" {
        return Err(usage("only `serve` takes `--allow-fs`"));
    }
    if a.json && !JSON_COMMANDS.contains(&cmd.as_str()) {
        let (last, rest) = JSON_COMMANDS.split_last().expect("non-empty");
        let rest: Vec<String> = rest.iter().map(|c| format!("`{c}`")).collect();
        return Err(usage(&format!(
            "only {} and `{last}` take `--json`",
            rest.join(", ")
        )));
    }
    // `lib upgrade` always prints JSON (A1 T9).
    let upgrade = cmd == "lib" && a.positional.first().map(String::as_str) == Some("upgrade");
    if a.full_hashes && !a.json && !upgrade {
        return Err(usage("`--full-hashes` goes with `--json` or `lib upgrade`"));
    }
    if (a.namespace.is_some() || a.include_libs) && !matches!(cmd.as_str(), "ls" | "find") {
        return Err(usage(
            "only `ls` and `find` take `--namespace` and `--include-libs`",
        ));
    }
    if a.kinds.is_some() && !matches!(cmd.as_str(), "ls" | "find") {
        return Err(usage("only `ls` and `find` take `--kinds`"));
    }
    if cmd == "migrate" {
        if a.codebase.is_some()
            || a.main.is_some()
            || a.out.is_some()
            || a.trials.is_some()
            || a.seed.is_some()
        {
            return Err(usage(
                "`migrate` takes no `--codebase`, `--main`, `-o`, `--trials` or `--seed`",
            ));
        }
        let [old, new] = a.positional.as_slice() else {
            return Err(usage(&format!(
                "`migrate` takes 2 arguments (the old and the new file), got {}",
                a.positional.len()
            )));
        };
        return migrate(PathBuf::from(old), PathBuf::from(new));
    }
    let Some(codebase) = a.codebase.clone() else {
        return Err(usage("missing `--codebase <file>`"));
    };
    let no_extra = |a: &Args, n: usize| {
        if a.positional.len() == n {
            Ok(())
        } else {
            Err(usage(&format!(
                "`{cmd}` takes {n} argument(s), got {}",
                a.positional.len()
            )))
        }
    };
    let only_codebase = |a: &Args| {
        if a.main.is_some() || a.out.is_some() || a.trials.is_some() || a.seed.is_some() {
            Err(usage(&format!(
                "`{cmd}` takes no `--main`, `-o`, `--trials` or `--seed`"
            )))
        } else {
            Ok(())
        }
    };
    match cmd.as_str() {
        "serve" => {
            no_extra(&a, 0)?;
            only_codebase(&a)?;
            serve(codebase, a.allow_net, a.allow_fs)
        }
        "define" => {
            no_extra(&a, 1)?;
            only_codebase(&a)?;
            define(codebase, &a.positional[0], a.output(), a.dry_run)
        }
        "update" => {
            no_extra(&a, 2)?;
            only_codebase(&a)?;
            update(
                codebase,
                a.positional[0].clone(),
                &a.positional[1],
                a.output(),
                a.dry_run,
            )
        }
        "fill" => {
            no_extra(&a, 3)?;
            only_codebase(&a)?;
            fill(
                codebase,
                a.positional[0].clone(),
                a.positional[1].clone(),
                &a.positional[2],
                a.output(),
                a.dry_run,
            )
        }
        "patch" => {
            no_extra(&a, 3)?;
            only_codebase(&a)?;
            patch(
                codebase,
                a.positional[0].clone(),
                a.positional[1].clone(),
                &a.positional[2],
                a.at.clone(),
                a.output(),
                a.dry_run,
            )
        }
        "eval" => {
            no_extra(&a, 1)?;
            if a.main.is_some() || a.out.is_some() || a.trials.is_some() {
                return Err(usage("`eval` takes no `--main`, `-o` or `--trials`"));
            }
            eval(codebase, a.positional[0].clone(), a.seed, a.real_clock)
        }
        "debug" => {
            only_codebase(&a)?;
            let target = match (a.positional.as_slice(), a.replay) {
                ([expr], None) => {
                    if a.implementation.is_some() {
                        return Err(usage("`--implementation` needs `--replay`"));
                    }
                    json!({ "expr": expr })
                }
                ([], Some(property)) => {
                    let mut r = json!({ "property": property });
                    if let Some(i) = a.implementation {
                        r["implementation"] = json!(i);
                    }
                    json!({ "replay": r })
                }
                _ => {
                    return Err(usage(
                        "`debug` takes either an expression or `--replay <property>`",
                    ));
                }
            };
            debug::run(codebase, target, a.breaks, a.max_steps, a.timeout_ms)
        }
        "build" => {
            no_extra(&a, 0)?;
            if a.trials.is_some() || a.seed.is_some() {
                return Err(usage("`build` takes no `--trials` or `--seed`"));
            }
            let Some(main) = a.main else {
                return Err(usage("`build` needs `--main <name>`"));
            };
            let Some(out) = a.out else {
                return Err(usage("`build` needs `-o <out>`"));
            };
            build(codebase, main, out)
        }
        "check" => {
            if a.positional.len() > 1 {
                return Err(usage("`check` takes at most one name"));
            }
            if a.main.is_some() || a.out.is_some() {
                return Err(usage("`check` takes no `--main` or `-o`"));
            }
            if a.adequacy {
                let Some(name) = a.positional.first().cloned() else {
                    return Err(usage("`check --adequacy` needs a name"));
                };
                return adequacy(codebase, name, a.target, a.trials, a.seed);
            }
            check(
                codebase,
                a.positional.first().cloned(),
                a.trials,
                a.seed,
                a.exhaustive,
                a.prove,
            )
        }
        "lock" | "unlock" => {
            no_extra(&a, 1)?;
            only_codebase(&a)?;
            lock(codebase, a.positional[0].clone(), cmd == "lock")
        }
        "locks" => {
            no_extra(&a, 0)?;
            only_codebase(&a)?;
            locks(codebase)
        }
        "assumptions" => {
            no_extra(&a, 0)?;
            only_codebase(&a)?;
            assumptions(codebase)
        }
        "export" => {
            no_extra(&a, 1)?;
            only_codebase(&a)?;
            export(codebase, PathBuf::from(&a.positional[0]))
        }
        "import" => {
            no_extra(&a, 1)?;
            only_codebase(&a)?;
            import(codebase, PathBuf::from(&a.positional[0]))
        }
        "notes" => {
            no_extra(&a, 1)?;
            only_codebase(&a)?;
            notes(codebase, a.positional[0].clone())
        }
        "note" => {
            only_codebase(&a)?;
            let Some((sub, args)) = a.positional.split_first() else {
                return Err(usage("`note` needs `add`, `edit` or `rm`"));
            };
            note(codebase, sub, args)
        }
        "view" => {
            no_extra(&a, 1)?;
            only_codebase(&a)?;
            view(codebase, a.positional[0].clone(), a.output())
        }
        "context" => {
            no_extra(&a, 1)?;
            only_codebase(&a)?;
            context(codebase, a.positional[0].clone(), a.output())
        }
        "ls" => {
            if a.positional.len() > 1 {
                return Err(usage("`ls` takes at most one prefix"));
            }
            only_codebase(&a)?;
            ls(codebase, a.positional.first().cloned(), &a)
        }
        "typeof" => {
            no_extra(&a, 1)?;
            only_codebase(&a)?;
            typeof_(codebase, a.positional[0].clone(), a.output())
        }
        "find" => {
            no_extra(&a, 1)?;
            only_codebase(&a)?;
            find(codebase, a.positional[0].clone(), &a)
        }
        "lib" => {
            only_codebase(&a)?;
            let Some((sub, args)) = a.positional.split_first() else {
                return Err(usage(
                    "`lib` needs `install`, `upgrade`, `remove`, `ls`, `pack` or `unmount`",
                ));
            };
            lib(codebase, sub, args, &a)
        }
        other => Err(usage(&format!("unknown command `{other}`"))),
    }
}

fn main() -> ExitCode {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    run(&argv).unwrap_or_else(|code| code)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exit_statuses_saturate() {
        assert_eq!(exit_status(0), 0);
        assert_eq!(exit_status(7), 7);
        assert_eq!(exit_status(255), 255);
        assert_eq!(exit_status(256), 255);
        assert_eq!(exit_status(-1), 255);
    }

    #[test]
    fn flags_in_any_order() {
        let s = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let a = parse(&s(&["-o", "out", "--main", "main", "--codebase", "c.db"])).unwrap();
        assert_eq!(a.codebase, Some(PathBuf::from("c.db")));
        assert_eq!(a.main.as_deref(), Some("main"));
        assert_eq!(a.out, Some(PathBuf::from("out")));
        assert!(parse(&s(&["--bogus"])).is_err());
        assert!(parse(&s(&["--codebase"])).is_err());
        let a = parse(&s(&["--codebase", "c", "--", "--x"])).unwrap();
        assert_eq!(a.positional, vec!["--x".to_string()]);
        let a = parse(&s(&["--codebase=c.db", "x"])).unwrap();
        assert_eq!(a.codebase, Some(PathBuf::from("c.db")));
        assert_eq!(a.positional, vec!["x".to_string()]);
        assert!(parse(&s(&["-h"])).unwrap().help);
        assert!(!parse(&s(&["--", "-h"])).unwrap().help);
    }
}
