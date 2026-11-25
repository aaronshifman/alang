//! The `alang` command.
//!
//! ```text
//! alang guide
//! alang migrate <old-file> <new-file>
//! alang serve  --codebase <file>
//! alang define --codebase <file> <source-file>
//! alang eval   --codebase <file> '<expr>'
//! alang debug  --codebase <file> ('<expr>' | --replay <property> [--implementation <name>])
//!              [--max-steps n] [--timeout-ms n]
//! alang check  --codebase <file> [name] [--trials n] [--seed s|random] [--exhaustive]
//! alang check  --codebase <file> --adequacy [--target <def>] <name>
//! alang lock   --codebase <file> <name>
//! alang unlock --codebase <file> <name>
//! alang locks  --codebase <file>
//! alang assumptions --codebase <file>
//! alang notes  --codebase <file> <name>
//! alang note   add  --codebase <file> <name> <text-file|->
//! alang note   edit --codebase <file> <name> <id> <text-file|->
//! alang note   rm   --codebase <file> <name> <id>
//! alang find   --codebase <file> [--docs] <pattern>
//! alang build  --codebase <file> --main <name> -o <out>
//! alang export --codebase <file> <dir>
//! alang import --codebase <file> <dir>
//! alang lib install --codebase <file> <bundle-dir|builtin> [--as <mount>]
//! alang lib upgrade --codebase <file> <mount> <bundle-dir|builtin> [--dry-run]
//! alang lib remove  --codebase <file> <mount> [--force]
//! alang lib ls      --codebase <file>
//! alang lib pack    --codebase <file> <namespace> <out-dir> [--name <n>] [--version <v>]
//! alang lib unmount --codebase <file> <mount> --keep
//! alang --help
//! ```
//!
//! Diagnostics go to stderr as one JSON object per line. Exit status: 0 on success, 1 on
//! diagnostics, 2 on a usage error, 101 on an `eval.*` fault, and `n` (or 255 when `n` is
//! outside 0–255) when the evaluated program calls `exit n`.

#![allow(clippy::result_large_err)]

use std::io::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use alang_interp::{Config, EvalOutcome, ProcessIo, eval_with};
use alang_mcp::{Reply, Worker};
use alang_store::Kind;
use alang_syntax::Diagnostic;
use serde_json::json;

use alang_mcp::tree;

const USAGE: &str = "usage:
  alang guide
  alang migrate <old-file> <new-file>
  alang serve  --codebase <file>
  alang define --codebase <file> <source-file>
  alang eval   --codebase <file> '<expr>'
  alang debug  --codebase <file> ('<expr>' | --replay <property> [--implementation <name>])
               [--max-steps n] [--timeout-ms n]
  alang check  --codebase <file> [name] [--trials n] [--seed s|random] [--exhaustive]
  alang check  --codebase <file> --adequacy [--target <def>] <name>
  alang lock   --codebase <file> <name>
  alang unlock --codebase <file> <name>
  alang locks  --codebase <file>
  alang assumptions --codebase <file>
  alang notes  --codebase <file> <name>
  alang note   add  --codebase <file> <name> <text-file|->
  alang note   edit --codebase <file> <name> <id> <text-file|->
  alang note   rm   --codebase <file> <name> <id>
  alang find   --codebase <file> [--docs] <pattern>
  alang build  --codebase <file> --main <name> -o <out>
  alang export --codebase <file> <dir>
  alang import --codebase <file> <dir>
  alang lib install --codebase <file> <bundle-dir|builtin> [--as <mount>]
  alang lib upgrade --codebase <file> <mount> <bundle-dir|builtin> [--dry-run]
  alang lib remove  --codebase <file> <mount> [--force]
  alang lib ls      --codebase <file>
  alang lib pack    --codebase <file> <namespace> <out-dir> [--name <n>] [--version <v>]
  alang lib unmount --codebase <file> <mount> --keep
  alang --help

`alang guide` prints the language guide (the MCP server's agent instructions).

`alang migrate` copies an image made by an older alang into a new file in the current format,
by export and import; the old file is left untouched. Properties the effect rules now refuse
come along in `todo`.

`debug` runs an expression paused (or, with `--replay`, a property's most recent failing
check, paused at its entry) and reads commands from stdin, one per line: `s` step, `n` next,
`f` finish, `c` continue, `b NAME` / `b -NAME` set / remove a breakpoint, `bt` frames and
locals, `p EXPR` / `p@K EXPR` evaluate in frame 0 / K, `q` quit (as does end of input). Errors
are diagnostics on stderr and the REPL goes on. It exits with 1 if the run faulted.

`--codebase=<file>` also works. `define` and `serve` create the codebase if it is missing;
`eval` and `build` need an existing one. `check` runs specs and laws and exits with 1 unless
every property passed. `--exhaustive` runs each property on every input up to a size that
grows until the time (30 s) runs out.

`lock` approves a spec's properties (or a law) as they are now: agents can no longer change or remove them. `check --adequacy` mutates the implementation and exits with 1 unless every mutant ran and was killed (a subject with no mutants passes); it refuses a spec that does not already pass. `ALANG_CHECK_TIME_MS` also sets its time budget. `unlock` on a spec or law with nothing locked is not an error; on a name with no spec or law, it is. `lock` on a definition also locks its `(assume-total NAME)` claim. `assumptions` lists those claims, one `NAME<TAB>current|stale` line each, with `<TAB>locked` or `<TAB>drifted` when locked.

`export` writes one source file per name under <dir> (for git; a namespaced name under a `(namespace …)` header with short names), and notes as
Markdown under <dir>/docs, and locks in <dir>/locks.txt; each installed library goes to
<dir>/libs/<mount segments>/ as a bundle instead of per-name files. It refuses while `todo` has
entries. `import` builds a new codebase file from such a directory, installing its libraries
first.

`lib` manages libraries: bundles made by `lib pack`, installed read-only under `lib.NAME` (or
`--as <mount>`). `upgrade` swaps in a new version and moves the code that uses it, printing a
JSON report (`--dry-run` only reports). `remove` refuses while code uses the library, unless
`--force`, which puts that code in `todo`. `unmount --keep` keeps the names as editable code.
`pack` needs `--version` unless the namespace is itself a mounted library.";

/// The exit status for diagnostics that are not faults.
const ERROR: u8 = 1;
/// The exit status for a usage error.
const USAGE_ERROR: u8 = 2;
/// The exit status for a runtime fault (`eval.*`).
const FAULT: u8 = 101;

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
    /// `--as <mount>` (`lib install`).
    mount_as: Option<String>,
    /// `--dry-run` was given (`lib upgrade` only reports).
    dry_run: bool,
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
    positional: Vec<String>,
    /// `-h` or `--help` was given.
    help: bool,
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
            "--force" if flags => a.force = true,
            "--keep" if flags => a.keep = true,
            "--name" if flags => a.name = Some(value(arg)?),
            "--version" if flags => a.version = Some(value(arg)?),
            "--replay" if flags => a.replay = Some(value(arg)?),
            "--implementation" if flags => a.implementation = Some(value(arg)?),
            "--max-steps" | "--timeout-ms" if flags => {
                let v = value(arg)?;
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
    let mut err = std::io::stderr().lock();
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
    if ds.iter().any(|d| d.code.starts_with("eval.")) {
        ExitCode::from(FAULT)
    } else {
        ExitCode::from(ERROR)
    }
}

fn open(codebase: PathBuf) -> Result<Worker, ExitCode> {
    Worker::open(codebase).map_err(|d| fail(&[d]))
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

/// The line `define` and `import` print for an item.
fn item_line(i: &alang_store::Item) -> String {
    match i.kind {
        Kind::Data => i.type_text.clone(),
        Kind::Term | Kind::Spec | Kind::Law => format!("{} : {}", i.name, i.type_text),
        Kind::Assumption => format!("(assume-total {})", i.name),
    }
}

/// The check lines after a mutation. A check that errors or panics must not fail the mutation
/// that already committed, so it becomes one `checks: unchecked (...)` line saying why.
fn mutation_check_lines(
    r: std::thread::Result<Result<Vec<alang_check::CheckResult>, Diagnostic>>,
) -> Vec<String> {
    let why = match r {
        Ok(Ok(rs)) => return rs.iter().map(check_line).collect(),
        Ok(Err(e)) => format!("{}: {}", e.code, e.message),
        Err(_) => "internal: the checker panicked".to_string(),
    };
    vec![format!("checks: unchecked ({why})")]
}

fn define(codebase: PathBuf, file: &str) -> Result<ExitCode, ExitCode> {
    let source = std::fs::read_to_string(file).map_err(|e| {
        fail(&[Diagnostic::new(
            "cli.read",
            format!("cannot read `{file}`: {e}"),
        )])
    })?;
    let w = open(codebase)?;
    let r: Reply = w.call_blocking(move |st| {
        let d = st.cb.define(&source)?;
        st.changed();
        let mut lines: Vec<String> = d.items.iter().map(item_line).collect();
        // The definitions are committed; a failing check must not turn that into an error.
        let scope = alang_check::Scope::touched(d.items.iter().map(|i| (i.kind, i.name.as_str())));
        // `ALANG_CHECK_TIME_MS` overrides the budget (see `State::check_time`).
        let default = alang_check::CheckConfig::default();
        let cfg = alang_check::CheckConfig {
            time: st.check_budget(default.time),
            ..default
        };
        lines.extend(mutation_check_lines(catch_unwind(AssertUnwindSafe(|| {
            alang_check::check(&mut st.cb, &scope, &cfg)
        }))));
        Ok(json!(lines))
    });
    let v = r.map_err(|ds| fail(&ds))?;
    for line in v.as_array().into_iter().flatten() {
        println!("{}", line.as_str().unwrap_or_default());
    }
    Ok(ExitCode::SUCCESS)
}

fn eval(codebase: PathBuf, expr: String) -> Result<ExitCode, ExitCode> {
    let w = open_existing(codebase)?;
    let r: Reply = w.call_blocking(move |st| {
        let mut io = ProcessIo { args: Vec::new() };
        let e = eval_with(
            &st.cb,
            &expr,
            &Config::default(),
            &mut st.cache,
            Some(&mut io),
        )?;
        // Splice output and the program's own have both gone to stdout, in that order.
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

/// What the `debug` REPL takes, for the hint on a command it does not know.
const DEBUG_COMMANDS: &str = "commands: s (step), n (next), f (finish), c (continue), b NAME / \
b -NAME (set / remove a breakpoint), bt (frames), p EXPR / p@K EXPR (evaluate in frame 0 / K), \
q (quit)";

/// A `debug` REPL: a thin client over the `debug_*` tools, on one worker for its whole life.
struct Repl {
    w: Worker,
    session: u64,
    /// The session is gone (its program finished, or a final fault ended it outright).
    ended: bool,
    /// The run ended with a fault, inspected or not: the REPL exits with 1.
    faulted: bool,
}

/// A command the REPL does not understand.
fn bad_command(message: String) -> Vec<Diagnostic> {
    vec![Diagnostic::new("cli.debug_command", message).hint(DEBUG_COMMANDS)]
}

/// Prints `text` as the program wrote it, ending it with a newline so the REPL's next line
/// starts on its own.
fn program_output(text: &str, out: &mut dyn Write) {
    let _ = out.write_all(text.as_bytes());
    if !text.ends_with('\n') {
        let _ = out.write_all(b"\n");
    }
    let _ = out.flush();
}

impl Repl {
    fn call(&self, tool: &'static str, input: serde_json::Value) -> Reply {
        self.w
            .call_blocking(move |st| alang_mcp::tools::dispatch(st, tool, input))
    }

    /// Prints a stop (after the program's output): its location (`returned V` first after a
    /// `finish`), `=> V`, `exit N`, or `error[CODE]: MESSAGE` with the location and the callers.
    /// Notes whether the session has ended or the run faulted.
    fn report(&mut self, r: &serde_json::Value) {
        if let Some(s) = r["stdout"].as_str() {
            program_output(s, &mut std::io::stdout());
        }
        if let Some(s) = r["stderr"].as_str() {
            program_output(s, &mut std::io::stderr());
        }
        let at = |l: &serde_json::Value| l["at"].as_str().map(|s| println!("{s}"));
        if let Some(f) = r.get("fault") {
            println!(
                "error[{}]: {}",
                f["code"].as_str().unwrap_or_default(),
                f["message"].as_str().unwrap_or_default()
            );
            at(&r["location"]);
            // The backtrace's first line is the location itself.
            for line in r["backtrace"].as_array().into_iter().flatten().skip(1) {
                println!("  {}", line.as_str().unwrap_or_default());
            }
            self.faulted |= r["final"].as_bool().unwrap_or(false);
        } else if let Some(v) = r.get("value") {
            println!("=> {}", v.as_str().unwrap_or_default());
        } else if let Some(n) = r.get("exit_code") {
            println!("exit {n}");
        } else {
            if let Some(v) = r["returned"].as_str() {
                println!("returned {v}");
            }
            at(&r["location"]);
        }
        self.ended |= r["ended"].as_bool().unwrap_or(false);
    }

    /// Prints `debug_frames`: `#K at` and one `    name = value` line per local, under a
    /// `task N (spawned in `S`):` heading per task when there are several.
    fn frames(v: &serde_json::Value) {
        let tasks = v["tasks"].as_array().map(Vec::as_slice).unwrap_or_default();
        let several = tasks.len() > 1;
        for t in tasks {
            if several {
                match t["spawned_in"].as_str() {
                    Some(s) => println!("task {} (spawned in `{s}`):", t["task"]),
                    None => println!("task {}:", t["task"]),
                }
            }
            let mut next = 0;
            for f in t["frames"].as_array().into_iter().flatten() {
                let k = f["frame"].as_u64().unwrap_or_default();
                if k > next {
                    println!("… {} more frames", k - next);
                }
                next = k + 1;
                let l = &f["location"];
                // Under a heading, the task suffix would only repeat it.
                let at = match (several, l["text"].as_str()) {
                    (false, _) => l["at"].as_str().unwrap_or_default().to_string(),
                    (true, Some(text)) => {
                        format!("in {}: {text}", l["name"].as_str().unwrap_or_default())
                    }
                    (true, None) => format!("in {}", l["name"].as_str().unwrap_or_default()),
                };
                println!("#{k} {at}");
                for local in f["locals"].as_array().into_iter().flatten() {
                    println!(
                        "    {} = {}",
                        local["name"].as_str().unwrap_or_default(),
                        local["value"].as_str().unwrap_or_default()
                    );
                }
            }
        }
    }

    /// Runs one command line. Returns whether the REPL should stop.
    fn command(&mut self, line: &str) -> Result<bool, Vec<Diagnostic>> {
        let (cmd, rest) = line
            .split_once(char::is_whitespace)
            .map_or((line, ""), |(c, r)| (c, r.trim()));
        let session = self.session;
        let mode = match cmd {
            "s" => Some("step"),
            "n" => Some("next"),
            "f" => Some("finish"),
            "c" => Some("continue"),
            _ => None,
        };
        let bare = |c: &str| {
            if rest.is_empty() {
                Ok(())
            } else {
                Err(bad_command(format!("`{c}` takes no argument")))
            }
        };
        if let Some(mode) = mode {
            bare(cmd)?;
            let r = self.call("debug_step", json!({ "session": session, "mode": mode }))?;
            self.report(&r);
            return Ok(false);
        }
        match cmd {
            "q" => {
                bare(cmd)?;
                Ok(true)
            }
            "bt" => {
                bare(cmd)?;
                Self::frames(&self.call("debug_frames", json!({ "session": session }))?);
                Ok(false)
            }
            "b" => {
                let (name, enable) = match rest.strip_prefix('-') {
                    Some(n) => (n.trim(), false),
                    None => (rest, true),
                };
                if name.is_empty() || name.contains(char::is_whitespace) {
                    return Err(bad_command(
                        "`b` takes one name (`b -NAME` removes it)".into(),
                    ));
                }
                let r = self.call(
                    "debug_break",
                    json!({ "session": session, "name": name, "enable": enable }),
                )?;
                let reach = if r["reachable"].as_bool() == Some(false) {
                    " (the program never reaches it)"
                } else {
                    ""
                };
                if enable {
                    println!("breakpoint on {name}{reach}");
                } else {
                    println!("no breakpoint on {name}");
                }
                Ok(false)
            }
            p if p == "p" || p.starts_with("p@") => {
                let frame: usize = match p.strip_prefix("p@") {
                    None => 0,
                    Some(k) => k.parse().map_err(|_| {
                        bad_command(format!("`{p}`: the frame after `p@` must be a number"))
                    })?,
                };
                if rest.is_empty() {
                    return Err(bad_command(format!("`{p}` needs an expression")));
                }
                let v = self.call(
                    "debug_eval",
                    json!({ "session": session, "frame": frame, "expr": rest }),
                )?;
                println!("=> {}", v["value"].as_str().unwrap_or_default());
                Ok(false)
            }
            other => Err(bad_command(format!("unknown command `{other}`"))),
        }
    }
}

/// `alang debug`: starts a session on `target` (`{expr}` or `{replay}`), prints where it
/// paused, then runs commands from stdin until `q`, the end of input, or the session ending.
/// Exits with 1 if the run faulted (a final fault, inspected afterwards or not).
fn debug(
    codebase: PathBuf,
    mut target: serde_json::Value,
    max_steps: Option<u64>,
    timeout_ms: Option<u64>,
) -> Result<ExitCode, ExitCode> {
    use std::io::{BufRead, IsTerminal};
    if let Some(n) = max_steps {
        target["max_steps"] = json!(n);
    }
    if let Some(n) = timeout_ms {
        target["timeout_ms"] = json!(n);
    }
    let w = open_existing(codebase)?;
    let r: Reply = w.call_blocking(move |st| alang_mcp::tools::dispatch(st, "debug_start", target));
    let r = r.map_err(|ds| fail(&ds))?;
    let mut repl = Repl {
        w,
        session: r["session"].as_u64().unwrap_or_default(),
        ended: false,
        faulted: false,
    };
    repl.report(&r);
    let stdin = std::io::stdin();
    let prompt = stdin.is_terminal();
    let mut lines = stdin.lock().lines();
    while !repl.ended {
        if prompt {
            eprint!("(debug) ");
            let _ = std::io::stderr().flush();
        }
        let Some(Ok(line)) = lines.next() else { break };
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        match repl.command(line) {
            Ok(true) => break,
            Ok(false) => {}
            Err(ds) => print_diagnostics(&ds),
        }
    }
    if !repl.ended
        && let Err(ds) = repl.call("debug_end", json!({ "session": repl.session }))
    {
        print_diagnostics(&ds);
    }
    Ok(if repl.faulted {
        ExitCode::from(ERROR)
    } else {
        ExitCode::SUCCESS
    })
}

/// One line per check result: `name: status` with a pass's evidence (and, for random trials,
/// the seed), then the counterexample (with the seed that found it, or the size at which
/// enumeration found it) or fault.
fn check_line(r: &alang_check::CheckResult) -> String {
    use alang_check::{Evidence, Status};
    let mut s = format!("{}: {}", r.property, r.status_text());
    if r.status == Status::Passed && r.evidence == Some(Evidence::Sampled) {
        s.pop();
        s.push_str(&format!(", seed {})", r.seed));
    }
    if let Some(ce) = &r.counterexample {
        let found = match r.evidence {
            Some(Evidence::Exhaustive { bound, .. }) => format!("exhaustive, size {bound}"),
            _ => format!("seed {}", r.seed),
        };
        s.push_str(&format!(" with {} ({found})", ce.join(" ")));
    }
    if let Some(f) = &r.fault {
        s.push_str(&format!(" ({f})"));
    }
    if r.drifted {
        s.push_str(" [drifted: re-approve with `alang lock`]");
    }
    for w in &r.warnings {
        s.push_str(&format!("; warning {}: {}", w.code, w.message));
    }
    s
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
) -> Result<ExitCode, ExitCode> {
    use alang_check::{CheckConfig, Scope, Status};
    let mut cfg = CheckConfig {
        // Deepening runs until the time is up, so an exhaustive check gets MCP's 30 s, not 10 min.
        time: std::time::Duration::from_secs(if exhaustive { 30 } else { 600 }),
        exhaustive,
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
        let rs = alang_check::check(&mut st.cb, &scope, &cfg).map_err(|d| vec![d])?;
        let failed = rs.iter().any(|r| r.status != Status::Passed);
        Ok(json!({ "lines": rs.iter().map(check_line).collect::<Vec<_>>(), "failed": failed }))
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
        if let Some(w) = &a.warning
            && total > 0
        {
            lines.push(format!("warning check.no_mutants: {w}"));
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
        let ns = st.cb.notes(&name).map_err(|d| vec![d])?;
        Ok(json!(tree::render_notes(&ns)))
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

fn find(codebase: PathBuf, pattern: String, docs: bool) -> Result<ExitCode, ExitCode> {
    let w = open_existing(codebase)?;
    let r: Reply = w.call_blocking(move |st| {
        let items = if docs {
            st.cb.find_notes(&pattern).map_err(|d| vec![d])?
        } else {
            st.cb.find(&pattern)?
        };
        let lines: Vec<String> = items
            .iter()
            .map(|i| {
                if i.matched_notes.is_empty() {
                    item_line(i)
                } else {
                    let ids: Vec<String> =
                        i.matched_notes.iter().map(|n| format!("#{n}")).collect();
                    format!("{}  notes: {}", item_line(i), ids.join(" "))
                }
            })
            .collect();
        Ok(json!(lines))
    });
    let v = r.map_err(|ds| fail(&ds))?;
    for line in v.as_array().into_iter().flatten() {
        println!("{}", line.as_str().unwrap_or_default());
    }
    Ok(ExitCode::SUCCESS)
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
    let sources = tree::read_tree(dir).map_err(|ds| fail(&ds))?;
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
            fail(&ds)
        })?;
    link_into_place(&tmp, codebase)?;
    Ok(items)
}

/// Prints one `todo KIND NAME: REASON` line per entry in `codebase`'s todo.
fn print_todo(codebase: &Path) -> Result<(), ExitCode> {
    let cb = alang_store::Codebase::open(codebase).map_err(|d| fail(&[d]))?;
    for t in cb.todo().map_err(|d| fail(&[d]))? {
        println!("todo {} {}: {}", t.kind.as_str(), t.name, t.reason);
    }
    Ok(())
}

fn import(codebase: PathBuf, dir: PathBuf) -> Result<ExitCode, ExitCode> {
    refuse_existing(&codebase)?;
    let items = import_into(&codebase, &dir, tree::ImportOptions::default())?;
    for i in &items {
        println!("{}", item_line(i));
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

/// `alang migrate OLD NEW`: copies an image of any older format into a new file in the
/// current one (spec §6, plan A15), by export and import. OLD is opened read-only and left
/// untouched. Fresh locks and notes stay fresh; libraries keep their recorded sources.
fn migrate(old: PathBuf, new: PathBuf) -> Result<ExitCode, ExitCode> {
    if !old.is_file() {
        return Err(no_codebase(&old));
    }
    refuse_existing(&new)?;
    let cb = alang_store::Codebase::open_legacy(&old).map_err(|d| fail(&[d]))?;
    let snap = snapshot(&cb)?;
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
    let (name, version) = (a.name.clone(), a.version.clone());
    let r: Reply = w.call_blocking(move |st| {
        let one = |d| vec![d];
        let lines: Vec<String> = match (sub.as_str(), bundle) {
            ("install", Some((b, source))) => {
                let rows = st.cb.install(&b, mount_as.as_deref(), &source)?;
                st.changed();
                rows.iter()
                    .map(|l| format!("{} {} {}", l.mount, l.name, l.version))
                    .collect()
            }
            ("upgrade", Some((b, source))) => {
                let u = st.cb.upgrade(&args[0], &b, &source, dry_run)?;
                if !dry_run {
                    st.changed();
                }
                vec![alang_mcp::tools::upgrade_json(&u).to_string()]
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

fn serve(codebase: PathBuf) -> Result<ExitCode, ExitCode> {
    // Opened here, not in the server, so a refusal keeps its code and hint.
    let worker = Worker::open(codebase).map_err(|d| fail(&[d]))?;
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
    if (a.mount_as.is_some()
        || a.dry_run
        || a.force
        || a.keep
        || a.name.is_some()
        || a.version.is_some())
        && cmd.as_str() != "lib"
    {
        return Err(usage(
            "only `lib` takes `--as`, `--dry-run`, `--force`, `--keep`, `--name` and `--version`",
        ));
    }
    if (a.replay.is_some()
        || a.implementation.is_some()
        || a.max_steps.is_some()
        || a.timeout_ms.is_some())
        && cmd.as_str() != "debug"
    {
        return Err(usage(
            "only `debug` takes `--replay`, `--implementation`, `--max-steps` and `--timeout-ms`",
        ));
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
            serve(codebase)
        }
        "define" => {
            no_extra(&a, 1)?;
            only_codebase(&a)?;
            define(codebase, &a.positional[0])
        }
        "eval" => {
            no_extra(&a, 1)?;
            only_codebase(&a)?;
            eval(codebase, a.positional[0].clone())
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
            debug(codebase, target, a.max_steps, a.timeout_ms)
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
        "find" => {
            no_extra(&a, 1)?;
            only_codebase(&a)?;
            find(codebase, a.positional[0].clone(), a.docs)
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
    fn a_failed_check_becomes_one_unchecked_line() {
        let r =
            std::panic::catch_unwind(|| -> Result<Vec<alang_check::CheckResult>, Diagnostic> {
                panic!("x")
            });
        assert_eq!(
            mutation_check_lines(r),
            vec!["checks: unchecked (internal: the checker panicked)".to_string()]
        );
        assert_eq!(
            mutation_check_lines(Ok(Err(Diagnostic::new("store.broken", "boom")))),
            vec!["checks: unchecked (store.broken: boom)".to_string()]
        );
        assert!(mutation_check_lines(Ok(Ok(vec![]))).is_empty());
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
