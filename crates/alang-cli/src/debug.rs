//! `alang debug`: a line-oriented REPL over a paused debug session (debugger spec §4). It is a
//! thin client over the `debug_*` MCP tools, called through `tools::dispatch` on one worker that
//! stays open for the whole REPL; behaviour is the tools'.

use std::io::{BufRead, IsTerminal, Write};
use std::path::PathBuf;
use std::process::ExitCode;

use alang_mcp::{Reply, Worker};
use alang_syntax::Diagnostic;
use serde_json::{Value, json};

use crate::{ERROR, open_existing, print_diagnostics, write_diagnostics};

/// What the REPL takes, for the hint on a command it does not know.
const COMMANDS: &str = "commands: s (step), n (next), f (finish), c (continue), \
b PATH [when EXPR] / b -ID (set / remove a breakpoint), bl (breakpoints and watches), bt (frames), \
p EXPR / p@K EXPR (evaluate in frame 0 / K), w EXPR [I] / w@K EXPR [I] / w -ID (watch a Ref, \
an Array or element I / remove a watch), q (quit)";

/// One REPL command.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Cmd<'a> {
    /// `s`, `n`, `f`, `c`: `debug_step` with this mode.
    Step(&'static str),
    Frames,
    /// `b PATH [when EXPR]`: a breakpoint at a definition's node path (a bare name: its entry),
    /// stopping only when `EXPR` is true there if given.
    Break {
        path: &'a str,
        when: Option<&'a str>,
    },
    /// `b -ID`: removes breakpoint `ID`.
    Unbreak(u32),
    /// `bl`: the breakpoints, and the session's watches.
    Breaks,
    Eval {
        frame: usize,
        expr: &'a str,
    },
    /// `w EXPR [I]` / `w@K EXPR [I]`: watches the Ref or Array `EXPR` gives in frame 0 / K (its
    /// element `I`).
    Watch {
        frame: usize,
        expr: &'a str,
        index: Option<usize>,
    },
    /// `w -ID`: removes watch `ID`.
    Unwatch(u32),
    Quit,
}

/// A command the REPL does not understand.
fn bad_command(message: String) -> Vec<Diagnostic> {
    vec![Diagnostic::new("cli.debug_command", message).hint(COMMANDS)]
}

/// Splits a trailing element index off a watch's expression: `a [2]` (or `a[2]`) is `a` at 2.
fn watch_index(rest: &str) -> (&str, Option<usize>) {
    if let Some(open) = rest.strip_suffix(']').and_then(|r| r.rfind('['))
        && let Ok(i) = rest[open + 1..rest.len() - 1].trim().parse()
        && !rest[..open].trim().is_empty()
    {
        return (rest[..open].trim_end(), Some(i));
    }
    (rest, None)
}

/// An id after `-` (`b -ID`, `w -ID`).
fn minus_id(cmd: &str, id: &str, what: &str) -> Result<u32, Vec<Diagnostic>> {
    id.trim().parse().map_err(|_| {
        bad_command(format!(
            "`{cmd} -{}`: remove a {what} by its id, the number `{cmd}` printed (`bl` lists them)",
            id.trim()
        ))
    })
}

/// Parses one non-empty, trimmed command line.
pub(crate) fn parse_command(line: &str) -> Result<Cmd<'_>, Vec<Diagnostic>> {
    // `p@K` / `w@K` may run straight into its expression: `p@0(g 1)`.
    if let Some((c, after)) = line
        .strip_prefix("p@")
        .map(|a| ('p', a))
        .or_else(|| line.strip_prefix("w@").map(|a| ('w', a)))
    {
        let digits = after.len() - after.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        let frame = after[..digits].parse().map_err(|_| {
            bad_command(format!(
                "`{line}`: `{c}@` needs a frame number (`{c}@1 EXPR`)"
            ))
        })?;
        let expr = after[digits..].trim();
        if expr.is_empty() {
            return Err(bad_command(format!("`{c}@{frame}` needs an expression")));
        }
        if c == 'w' {
            let (expr, index) = watch_index(expr);
            return Ok(Cmd::Watch { frame, expr, index });
        }
        return Ok(Cmd::Eval { frame, expr });
    }
    let (cmd, rest) = line
        .split_once(char::is_whitespace)
        .map_or((line, ""), |(c, r)| (c, r.trim()));
    let bare = |c: Cmd<'static>| {
        if rest.is_empty() {
            Ok(c)
        } else {
            Err(bad_command(format!("`{cmd}` takes no argument")))
        }
    };
    match cmd {
        "s" => bare(Cmd::Step("step")),
        "n" => bare(Cmd::Step("next")),
        "f" => bare(Cmd::Step("finish")),
        "c" => bare(Cmd::Step("continue")),
        "bt" => bare(Cmd::Frames),
        "bl" => bare(Cmd::Breaks),
        "q" => bare(Cmd::Quit),
        "b" => {
            if let Some(id) = rest.strip_prefix('-') {
                return minus_id("b", id, "breakpoint").map(Cmd::Unbreak);
            }
            let (path, cond) = rest
                .split_once(char::is_whitespace)
                .map_or((rest, ""), |(p, c)| (p, c.trim()));
            let when = match cond.split_once(char::is_whitespace) {
                _ if cond.is_empty() => None,
                Some(("when", e)) => Some(e.trim()),
                _ => None,
            };
            if path.is_empty() || (!cond.is_empty() && when.is_none()) {
                return Err(bad_command(
                    "`b` takes a path and, optionally, `when EXPR` (`b -ID` removes a \
                     breakpoint)"
                        .into(),
                ));
            }
            Ok(Cmd::Break { path, when })
        }
        "w" if rest.is_empty() => Err(bad_command("`w` needs an expression".into())),
        "w" => {
            if let Some(id) = rest.strip_prefix('-') {
                return minus_id("w", id, "watch").map(Cmd::Unwatch);
            }
            let (expr, index) = watch_index(rest);
            Ok(Cmd::Watch {
                frame: 0,
                expr,
                index,
            })
        }
        "p" if rest.is_empty() => Err(bad_command("`p` needs an expression".into())),
        "p" => Ok(Cmd::Eval {
            frame: 0,
            expr: rest,
        }),
        other => Err(bad_command(format!("unknown command `{other}`"))),
    }
}

/// Whether diagnostics from `cmd` mean the session is gone (idle, stale, evicted, finished).
/// A step in the inspect-only state after a final fault gets `debug.ended` while the frames are
/// still there to inspect; anything else getting it means the session has ended.
pub(crate) fn gone(cmd: &Cmd, inspect_only: bool, ds: &[Diagnostic]) -> bool {
    ds.iter().any(|d| match d.code.as_str() {
        "debug.stale" | "debug.no_session" => true,
        "debug.ended" => !(inspect_only && matches!(cmd, Cmd::Step(_))),
        _ => false,
    })
}

/// A tool's text, reworded where it names a tool rather than a REPL command.
fn reword(s: &mut String) {
    const WORDS: [(&str, &str); 10] = [
        (
            "start a new one with `debug_start`",
            "run `alang debug` again",
        ),
        (
            "start a new session with `debug_start`",
            "run `alang debug` again",
        ),
        ("`debug_frames`", "`bt`"),
        ("`debug_breaks`", "`bl`"),
        ("`debug_unbreak`", "`b -ID`"),
        ("`debug_watch`", "`w`"),
        ("`debug_unwatch`", "`w -ID`"),
        ("`debug_eval`", "`p`"),
        ("`debug_end`", "`q`"),
        ("`debug_start`", "`alang debug`"),
    ];
    for (from, to) in WORDS {
        if s.contains(from) {
            *s = s.replace(from, to);
        }
    }
}

/// The tools' diagnostics, reworded where they name a tool rather than a REPL command.
pub(crate) fn for_cli(mut ds: Vec<Diagnostic>) -> Vec<Diagnostic> {
    for d in &mut ds {
        reword(&mut d.message);
        if let Some(h) = &mut d.hint {
            reword(h);
        }
    }
    ds
}

/// Writes `text` as the program wrote it, ending it with a newline so the REPL's next line
/// starts on its own.
fn program_output(text: &str, out: &mut dyn Write) {
    let _ = out.write_all(text.as_bytes());
    if !text.ends_with('\n') {
        let _ = out.write_all(b"\n");
    }
    let _ = out.flush();
}

/// What a stop says about the session.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Seen {
    /// The session is gone.
    pub ended: bool,
    /// The run ended with a fault.
    pub faulted: bool,
}

/// A watch's target as the REPL shows it: `EXPR`, or `EXPR[I]` for an element.
fn watch_target(w: &Value) -> String {
    let target = w["target"].as_str().unwrap_or_default();
    match w["index"].as_u64() {
        Some(i) => format!("{target}[{i}]"),
        None => target.to_string(),
    }
}

/// Writes a stop (after the program's output): its location (`returned V` first after a
/// `finish`; `watch N TARGET: OLD -> NEW` first after a watched write; ` (breakpoint N)` after
/// it when a breakpoint made the stop, whose condition's errors go to `err` after them, as
/// `print_diagnostics` writes diagnostics), `=> V`, `exit N`, or `error[CODE]: MESSAGE` with the
/// location and the callers.
pub(crate) fn report(r: &Value, out: &mut dyn Write, err: &mut dyn Write) -> Seen {
    if let Some(s) = r["stdout"].as_str() {
        program_output(s, out);
    }
    if let Some(s) = r["stderr"].as_str() {
        program_output(s, err);
    }
    let mut lines: Vec<String> = Vec::new();
    // A breakpoint condition's errors.
    let mut errors: Vec<Diagnostic> = Vec::new();
    let at = |l: &Value| l["at"].as_str().map(str::to_string);
    let mut seen = Seen {
        ended: r["ended"].as_bool().unwrap_or(false),
        faulted: false,
    };
    if let Some(f) = r.get("fault") {
        lines.push(format!(
            "error[{}]: {}",
            f["code"].as_str().unwrap_or_default(),
            f["message"].as_str().unwrap_or_default()
        ));
        lines.extend(at(&r["location"]));
        // The backtrace's first line is the location itself.
        for line in r["backtrace"].as_array().into_iter().flatten().skip(1) {
            lines.push(format!("  {}", line.as_str().unwrap_or_default()));
        }
        seen.faulted = r["final"].as_bool().unwrap_or(false);
    } else if let Some(v) = r.get("value") {
        lines.push(format!("=> {}", v.as_str().unwrap_or_default()));
    } else if let Some(n) = r.get("exit_code") {
        lines.push(format!("exit {n}"));
    } else {
        if let Some(v) = r["returned"].as_str() {
            lines.push(format!("returned {v}"));
        }
        if let Some(w) = r.get("watch") {
            // A push has no old value.
            let old = w["old"]
                .as_str()
                .map(|o| format!("{o} "))
                .unwrap_or_default();
            let why = match w["why"].as_str() {
                Some("no eq") => " (no eq: every write stops)".to_string(),
                Some(why) => format!(" ({why})"),
                None => String::new(),
            };
            lines.push(format!(
                "watch {} {}: {old}-> {}{why}",
                w["id"],
                watch_target(w),
                w["new"].as_str().unwrap_or_default()
            ));
        }
        let mut l = at(&r["location"]).unwrap_or_default();
        if let Some(b) = r.get("breakpoint") {
            l.push_str(&format!(" (breakpoint {})", b["id"]));
            // Its condition's errors, as diagnostics (written after the stop's lines).
            errors = b["errors"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|d| {
                    serde_json::from_value(d.clone()).unwrap_or_else(|_| {
                        Diagnostic::new(
                            "internal",
                            format!("a breakpoint error is not a diagnostic: {d}"),
                        )
                    })
                })
                .collect();
        }
        if !l.is_empty() {
            lines.push(l);
        }
    }
    for l in lines {
        let _ = writeln!(out, "{l}");
    }
    let _ = out.flush();
    write_diagnostics(&for_cli(errors), err);
    let _ = err.flush();
    seen
}

/// A breakpoint as `debug_break` and `debug_breaks` give it: `breakpoint N at PATH`, then
/// `when EXPR` (`, typed per hit` when it is typed where it stops) and `(orphaned: WHY)`.
fn breakpoint_line(b: &Value) -> String {
    let mut l = format!(
        "breakpoint {} at {}",
        b["id"],
        b["path"].as_str().unwrap_or_default()
    );
    if let Some(w) = b["when"].as_str() {
        l.push_str(&format!(" when {w}"));
        if b["typing"] == "per_hit" {
            l.push_str(" (typed per hit)");
        }
    }
    if let Some(why) = b["orphaned"].as_str() {
        l.push_str(&format!(" (orphaned: {why})"));
    }
    l
}

/// A watch as `debug_watch` and `debug_breaks` give it: `watch N TARGET = VALUE`.
fn watch_line(w: &Value) -> String {
    format!(
        "watch {} {} = {}",
        w["id"],
        watch_target(w),
        w["value"].as_str().unwrap_or_default()
    )
}

/// Writes `debug_watch`'s reply: the watch, then `debug.ended` if the session was ended while its
/// target was evaluated, so the REPL stops as it does for any session that has gone.
fn watched(r: &Value, session: u64, out: &mut dyn Write) -> Result<(), Vec<Diagnostic>> {
    let _ = writeln!(out, "{}", watch_line(r));
    if r["ended"] == true {
        return Err(vec![
            Diagnostic::new(
                "debug.ended",
                format!(
                    "debug session {session} has ended: it was ended while the watch's target \
                     was evaluated"
                ),
            )
            .hint("run `alang debug` again"),
        ]);
    }
    Ok(())
}

/// Writes `debug_breaks`: a line per breakpoint, then a line per watch; when the watches could
/// not be listed, why, as a diagnostic (so a session that has gone stops the REPL).
pub(crate) fn breaks(v: &Value, out: &mut dyn Write) -> Result<(), Vec<Diagnostic>> {
    let bs = v["breakpoints"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default();
    let ws = v["watches"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default();
    let error = v.get("watches_error");
    if bs.is_empty() && ws.is_empty() && error.is_none() {
        let _ = writeln!(out, "no breakpoints or watches");
    }
    for b in bs {
        let _ = writeln!(out, "{}", breakpoint_line(b));
    }
    for w in ws {
        let _ = writeln!(out, "{}", watch_line(w));
    }
    let _ = out.flush();
    match error {
        Some(e) => Err(vec![Diagnostic::new(
            e["code"].as_str().unwrap_or("internal"),
            e["message"].as_str().unwrap_or_default(),
        )]),
        None => Ok(()),
    }
}

/// Writes `debug_frames`: `#K at` and one `    name = value` line per local, under a
/// `task N (spawned in `S`):` heading per task when there are several, with `… N more frames`
/// where frames were left out.
pub(crate) fn frames(v: &Value, out: &mut dyn Write) {
    let tasks = v["tasks"].as_array().map(Vec::as_slice).unwrap_or_default();
    let several = tasks.len() > 1;
    for t in tasks {
        if several {
            let n = t["task"].as_u64().unwrap_or_default();
            let _ = match t["spawned_in"].as_str() {
                Some(s) => writeln!(out, "task {n} (spawned in `{s}`):"),
                None => writeln!(out, "task {n}:"),
            };
        }
        let mut next = 0;
        for f in t["frames"].as_array().into_iter().flatten() {
            let k = f["frame"].as_u64().unwrap_or_default();
            if k > next {
                let _ = writeln!(out, "… {} more frames", k - next);
            }
            next = k + 1;
            let l = &f["location"];
            let name = l["name"].as_str().unwrap_or_default();
            // Under a heading, the task suffix would only repeat it.
            let at = match (several, l["text"].as_str()) {
                (false, _) => l["at"].as_str().unwrap_or_default().to_string(),
                (true, Some(text)) => format!("in {name}: {text}"),
                (true, None) => format!("in {name}"),
            };
            let _ = writeln!(out, "#{k} {at}");
            for local in f["locals"].as_array().into_iter().flatten() {
                let _ = writeln!(
                    out,
                    "    {} = {}",
                    local["name"].as_str().unwrap_or_default(),
                    local["value"].as_str().unwrap_or_default()
                );
            }
        }
    }
    let _ = out.flush();
}

/// A REPL on one session.
struct Repl {
    w: Worker,
    session: u64,
    /// The session is gone (its program finished, a final fault ended it outright, or it went
    /// idle, stale or was evicted).
    ended: bool,
    /// The run ended with a fault, inspected or not: the REPL exits with 1.
    faulted: bool,
}

impl Repl {
    fn call(&self, tool: &'static str, input: Value) -> Reply {
        self.w
            .call_blocking(move |st| alang_mcp::tools::dispatch(st, tool, input))
    }

    fn seen(&mut self, s: Seen) {
        self.ended |= s.ended;
        self.faulted |= s.faulted;
    }

    /// Runs one command. Returns whether the REPL should stop.
    fn command(&mut self, cmd: &Cmd) -> Result<bool, Vec<Diagnostic>> {
        let (session, out) = (self.session, &mut std::io::stdout());
        match *cmd {
            Cmd::Quit => return Ok(true),
            Cmd::Step(mode) => {
                let r = self.call("debug_step", json!({ "session": session, "mode": mode }))?;
                let s = report(&r, out, &mut std::io::stderr());
                self.seen(s);
            }
            Cmd::Frames => frames(
                &self.call("debug_frames", json!({ "session": session }))?,
                out,
            ),
            Cmd::Break { path, when } => {
                let r = self.call("debug_break", break_input(path, when))?;
                let _ = writeln!(out, "{}", breakpoint_line(&r));
            }
            Cmd::Unbreak(id) => {
                self.call("debug_unbreak", json!({ "id": id }))?;
                let _ = writeln!(out, "removed breakpoint {id}");
            }
            Cmd::Breaks => breaks(
                &self.call("debug_breaks", json!({ "session": session }))?,
                out,
            )?,
            Cmd::Watch { frame, expr, index } => {
                let mut input = json!({ "session": session, "frame": frame, "expr": expr });
                if let Some(i) = index {
                    input["index"] = json!(i);
                }
                watched(&self.call("debug_watch", input)?, session, out)?;
            }
            Cmd::Unwatch(id) => {
                self.call("debug_unwatch", json!({ "session": session, "id": id }))?;
                let _ = writeln!(out, "removed watch {id}");
            }
            Cmd::Eval { frame, expr } => {
                let v = self.call(
                    "debug_eval",
                    json!({ "session": session, "frame": frame, "expr": expr }),
                )?;
                let _ = writeln!(out, "=> {}", v["value"].as_str().unwrap_or_default());
            }
        }
        let _ = out.flush();
        Ok(false)
    }
}

/// `debug_break`'s input.
fn break_input(path: &str, when: Option<&str>) -> Value {
    let mut input = json!({ "path": path });
    if let Some(w) = when {
        input["when"] = json!(w);
    }
    input
}

/// `alang debug`: sets `breaks` (`--break PATH [--when EXPR]`, printing each one's id), starts a
/// session on `target` (`{expr}` or `{replay}`), prints where it paused, then runs commands
/// from stdin until `q`, the end of input, or the session ending.
/// Exits with 1 if the run faulted (a final fault, inspected afterwards or not), if the session
/// could not start, or if stdin could not be read; the program's `exit n` is shown, not passed
/// on.
pub(crate) fn run(
    codebase: PathBuf,
    mut target: Value,
    breaks: Vec<(String, Option<String>)>,
    max_steps: Option<u64>,
    timeout_ms: Option<u64>,
) -> Result<ExitCode, ExitCode> {
    if let Some(n) = max_steps {
        target["max_steps"] = json!(n);
    }
    if let Some(n) = timeout_ms {
        target["timeout_ms"] = json!(n);
    }
    let w = open_existing(codebase)?;
    // Breakpoints are the server's: set before the session starts, it gets them.
    for (path, when) in breaks {
        let input = break_input(&path, when.as_deref());
        let r: Reply =
            w.call_blocking(move |st| alang_mcp::tools::dispatch(st, "debug_break", input));
        match r {
            Ok(b) => println!("{}", breakpoint_line(&b)),
            Err(ds) => {
                print_diagnostics(&for_cli(ds));
                return Err(ExitCode::from(ERROR));
            }
        }
    }
    let r: Reply = w.call_blocking(move |st| alang_mcp::tools::dispatch(st, "debug_start", target));
    let r = r.map_err(|ds| {
        // A session that never started: not a fault of the program's (status 1, not eval's 101).
        print_diagnostics(&for_cli(ds));
        ExitCode::from(ERROR)
    })?;
    let mut repl = Repl {
        w,
        session: r["session"].as_u64().unwrap_or_default(),
        ended: false,
        faulted: false,
    };
    let s = report(&r, &mut std::io::stdout(), &mut std::io::stderr());
    repl.seen(s);
    let stdin = std::io::stdin();
    let prompt = stdin.is_terminal();
    let mut input = stdin.lock();
    // Stdin failed, or the session vanished (idle, stale, evicted): the REPL could not finish.
    let mut aborted = false;
    let mut buf = Vec::new();
    while !repl.ended {
        if prompt {
            eprint!("(debug) ");
            let _ = std::io::stderr().flush();
        }
        buf.clear();
        match input.read_until(b'\n', &mut buf) {
            Ok(0) => break,
            Ok(_) => {}
            Err(e) => {
                print_diagnostics(&[Diagnostic::new(
                    "cli.read",
                    format!("cannot read a command from stdin: {e}"),
                )]);
                aborted = true;
                break;
            }
        }
        let Ok(line) = std::str::from_utf8(&buf) else {
            print_diagnostics(&[Diagnostic::new(
                "cli.read",
                "a command line is not valid UTF-8; it was skipped",
            )]);
            continue;
        };
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        // While the loop runs the session has not ended, so a final fault means inspect-only.
        let r = parse_command(line).and_then(|cmd| {
            let r = repl.command(&cmd);
            if let Err(ds) = &r
                && gone(&cmd, repl.faulted, ds)
            {
                repl.ended = true;
                aborted = true;
            }
            r
        });
        match r {
            Ok(true) => break,
            Ok(false) => {}
            Err(ds) => print_diagnostics(&for_cli(ds)),
        }
    }
    // A session still open is ended here, explicitly: the worker thread is not joined, so the
    // process could exit before its drop ends the session.
    if !repl.ended
        && let Err(ds) = repl.call("debug_end", json!({ "session": repl.session }))
    {
        print_diagnostics(&for_cli(ds));
    }
    Ok(exit_status(repl.faulted, aborted))
}

/// 1 if the run faulted or the REPL was cut short (stdin failed, the session vanished), else 0.
fn exit_status(faulted: bool, aborted: bool) -> ExitCode {
    if faulted || aborted {
        ExitCode::from(ERROR)
    } else {
        ExitCode::SUCCESS
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn d(code: &str) -> Vec<Diagnostic> {
        vec![Diagnostic::new(code, "m")]
    }

    #[test]
    fn a_fault_or_an_aborted_repl_is_status_1() {
        assert_eq!(exit_status(false, false), ExitCode::SUCCESS);
        assert_eq!(exit_status(true, false), ExitCode::from(ERROR));
        assert_eq!(exit_status(false, true), ExitCode::from(ERROR));
    }

    #[test]
    fn commands_parse() {
        assert_eq!(parse_command("s").unwrap(), Cmd::Step("step"));
        assert_eq!(parse_command("c").unwrap(), Cmd::Step("continue"));
        assert_eq!(parse_command("bt").unwrap(), Cmd::Frames);
        assert_eq!(parse_command("q").unwrap(), Cmd::Quit);
        let br = |path, when| Cmd::Break { path, when };
        assert_eq!(parse_command("b geo.area").unwrap(), br("geo.area", None));
        assert_eq!(
            parse_command("b f/body/fn-body/then").unwrap(),
            br("f/body/fn-body/then", None)
        );
        assert_eq!(
            parse_command("b f when (> x 3)").unwrap(),
            br("f", Some("(> x 3)"))
        );
        assert_eq!(
            parse_command("b f/body  when   (eq x (+ 1 2))").unwrap(),
            br("f/body", Some("(eq x (+ 1 2))"))
        );
        assert_eq!(parse_command("b -2").unwrap(), Cmd::Unbreak(2));
        assert_eq!(parse_command("bl").unwrap(), Cmd::Breaks);
        let w = |frame, expr, index| Cmd::Watch { frame, expr, index };
        assert_eq!(parse_command("w r").unwrap(), w(0, "r", None));
        assert_eq!(
            parse_command("w@1 (fst p) [3]").unwrap(),
            w(1, "(fst p)", Some(3))
        );
        assert_eq!(parse_command("w a[2]").unwrap(), w(0, "a", Some(2)));
        assert_eq!(parse_command("w@0(g 1)").unwrap(), w(0, "(g 1)", None));
        // A bracket that is not an index stays in the expression.
        assert_eq!(parse_command("w [x]").unwrap(), w(0, "[x]", None));
        assert_eq!(parse_command("w -1").unwrap(), Cmd::Unwatch(1));
        assert_eq!(
            parse_command("p (+ n  1)").unwrap(),
            Cmd::Eval {
                frame: 0,
                expr: "(+ n  1)"
            }
        );
        assert_eq!(
            parse_command("p@12 x").unwrap(),
            Cmd::Eval {
                frame: 12,
                expr: "x"
            }
        );
        assert_eq!(
            parse_command("p@0(g 1)").unwrap(),
            Cmd::Eval {
                frame: 0,
                expr: "(g 1)"
            }
        );
        for bad in [
            "p",
            "p@",
            "p@x y",
            "p@1",
            "s 1",
            "b",
            "b a b",
            "b -g",
            "frob",
            "bt x",
            "b f when",
            "b f wen x",
            "bl 1",
            "w",
            "w@",
            "w@1",
            "w -r",
        ] {
            let e = parse_command(bad).unwrap_err();
            assert_eq!(e[0].code, "cli.debug_command", "{bad}");
        }
    }

    #[test]
    fn a_vanished_session_stops_the_repl() {
        let step = Cmd::Step("step");
        let bt = Cmd::Frames;
        // After a final fault, stepping gets debug.ended but the frames are still there.
        assert!(!gone(&step, true, &d("debug.ended")));
        assert!(gone(&bt, true, &d("debug.ended")));
        assert!(gone(&step, false, &d("debug.ended")));
        for code in ["debug.stale", "debug.no_session"] {
            assert!(gone(&step, true, &d(code)), "{code}");
            assert!(gone(&bt, false, &d(code)), "{code}");
        }
        assert!(!gone(&bt, false, &d("type.mismatch")));
        assert!(!gone(&step, false, &d("debug.unavailable")));
    }

    #[test]
    fn a_watch_whose_session_ended_meanwhile_stops_the_repl() {
        let r = json!({ "id": 1, "target": "r", "value": "0" });
        let mut out = Vec::new();
        assert_eq!(watched(&r, 4, &mut out), Ok(()));
        assert_eq!(String::from_utf8(out).unwrap(), "watch 1 r = 0\n");
        let r = json!({ "id": 1, "target": "r", "value": "0", "ended": true });
        let mut out = Vec::new();
        let ds = watched(&r, 4, &mut out).unwrap_err();
        assert_eq!(String::from_utf8(out).unwrap(), "watch 1 r = 0\n");
        assert_eq!(ds[0].code, "debug.ended");
        assert!(
            ds[0].message.starts_with("debug session 4 has ended"),
            "{ds:?}"
        );
        let w = Cmd::Watch {
            frame: 0,
            expr: "r",
            index: None,
        };
        assert!(gone(&w, false, &ds));
    }

    #[test]
    fn hints_name_repl_commands() {
        let ds = for_cli(vec![
            Diagnostic::new(
                "debug.ended",
                "debug session 1 has ended: it was ended with `debug_end`",
            )
            .hint("start a new one with `debug_start`"),
            Diagnostic::new("mcp.bad_params", "no frame 9").hint("`debug_frames` lists the frames"),
        ]);
        assert_eq!(
            ds[0].message,
            "debug session 1 has ended: it was ended with `q`"
        );
        assert_eq!(ds[0].hint.as_deref(), Some("run `alang debug` again"));
        assert_eq!(ds[1].hint.as_deref(), Some("`bt` lists the frames"));
        let ds = for_cli(vec![
            Diagnostic::new("debug.no_breakpoint", "there is no breakpoint 3")
                .hint("`debug_breaks` lists the breakpoints and their ids"),
            Diagnostic::new("m", "`debug_unbreak`, `debug_watch`, `debug_unwatch`"),
        ]);
        assert_eq!(
            ds[0].hint.as_deref(),
            Some("`bl` lists the breakpoints and their ids")
        );
        assert_eq!(ds[1].message, "`b -ID`, `w`, `w -ID`");
    }

    fn text(f: impl FnOnce(&mut Vec<u8>)) -> String {
        let mut out = Vec::new();
        f(&mut out);
        String::from_utf8(out).unwrap()
    }

    #[test]
    fn frames_show_task_headings_and_elisions() {
        let loc = |name: &str, text: &str, task: u64| {
            json!({ "at": format!("in {name}: {text} (task {task}, spawned in `bad`)"),
                    "name": name, "text": text, "task": task })
        };
        let v = json!({ "tasks": [
            { "task": 0, "current": false, "frames": [
                { "frame": 0, "location": loc("bad", "(await a)", 0),
                  "locals": [{ "name": "a", "value": "<task>" }] },
            ] },
            { "task": 1, "current": true, "spawned_in": "bad", "elided": 40, "frames": [
                { "frame": 0, "location": loc("deep", "(/ 1 0)", 1), "locals": [] },
                { "frame": 41, "location": loc("deep", "(deep 1)", 1), "locals": [] },
            ] },
        ] });
        assert_eq!(
            text(|o| frames(&v, o)),
            "task 0:\n#0 in bad: (await a)\n    a = <task>\n\
             task 1 (spawned in `bad`):\n#0 in deep: (/ 1 0)\n… 40 more frames\n\
             #41 in deep: (deep 1)\n"
        );
        // One task: no heading, the location as the tool renders it.
        let v = json!({ "tasks": [{ "task": 0, "frames": [
            { "frame": 0, "location": { "at": "in g: (* n 2)", "name": "g", "text": "(* n 2)" },
              "locals": [{ "name": "n", "value": "6" }] },
        ] }] });
        assert_eq!(text(|o| frames(&v, o)), "#0 in g: (* n 2)\n    n = 6\n");
    }

    #[test]
    fn breakpoints_and_watches_list() {
        let v = json!({
            "breakpoints": [
                { "id": 1, "path": "g" },
                { "id": 2, "path": "f/body", "when": "(> x 1)", "typing": "once" },
                { "id": 3, "path": "id", "when": "(> x 1)", "typing": "per_hit" },
                { "id": 4, "path": "h", "orphaned": "`h` names nothing now" },
            ],
            "watches": [
                { "id": 1, "target": "r", "value": "(ref 2)" },
                { "id": 2, "target": "a", "index": 0, "value": "5" },
            ],
        });
        assert_eq!(
            text(|o| breaks(&v, o).unwrap()),
            "breakpoint 1 at g\n\
             breakpoint 2 at f/body when (> x 1)\n\
             breakpoint 3 at id when (> x 1) (typed per hit)\n\
             breakpoint 4 at h (orphaned: `h` names nothing now)\n\
             watch 1 r = (ref 2)\n\
             watch 2 a[0] = 5\n"
        );
        assert_eq!(
            text(|o| breaks(&json!({ "breakpoints": [], "watches": [] }), o).unwrap()),
            "no breakpoints or watches\n"
        );
        // The watches of a session that has gone: the breakpoints, then why.
        let v = json!({ "breakpoints": [{ "id": 1, "path": "g" }],
            "watches_error": { "code": "debug.ended", "message": "debug session 1 has ended" } });
        let mut ds = Vec::new();
        assert_eq!(
            text(|o| ds = breaks(&v, o).unwrap_err()),
            "breakpoint 1 at g\n"
        );
        assert_eq!(ds[0].code, "debug.ended");
        assert!(gone(&Cmd::Breaks, false, &ds));
    }

    #[test]
    fn stops_render() {
        let mut err = Vec::new();
        let mut out = Vec::new();
        let r = json!({
            "fault": { "code": "eval.div_by_zero", "message": "division by zero" },
            "location": { "at": "in f: (/ x 0)" },
            "backtrace": ["in f: (/ x 0)", "… 3 more frames", "in expr: (f 0)"],
            "final": true, "stdout": "hi", "stderr": "warn\n",
        });
        let s = report(&r, &mut out, &mut err);
        assert_eq!(
            s,
            Seen {
                ended: false,
                faulted: true
            }
        );
        assert_eq!(
            String::from_utf8(out).unwrap(),
            "hi\nerror[eval.div_by_zero]: division by zero\nin f: (/ x 0)\n  … 3 more frames\n  in expr: (f 0)\n"
        );
        assert_eq!(String::from_utf8(err).unwrap(), "warn\n");
        let one = |r: Value| {
            text(|o| {
                report(&r, o, &mut Vec::new());
            })
        };
        assert_eq!(one(json!({ "exit_code": 3, "ended": true })), "exit 3\n");
        assert_eq!(one(json!({ "value": "12", "ended": true })), "=> 12\n");
        assert_eq!(
            one(json!({ "returned": "12", "location": { "at": "in f: (g y)" } })),
            "returned 12\nin f: (g y)\n"
        );
        assert_eq!(
            one(json!({ "returned": null, "location": { "at": "in g: (* n 2)" } })),
            "in g: (* n 2)\n"
        );
        // A breakpoint's stop; its condition's errors go to stderr as diagnostics.
        assert_eq!(
            one(json!({ "location": { "at": "in g: (* n 2)" }, "breakpoint": { "id": 2 } })),
            "in g: (* n 2) (breakpoint 2)\n"
        );
        let mut err = Vec::new();
        let r = json!({ "location": { "at": "in g: (* n 2)" }, "breakpoint": { "id": 1,
            "errors": [{ "code": "eval.div_by_zero", "message": "division by zero",
                         "hint": "`debug_breaks` lists them" }] } });
        assert_eq!(
            text(|o| {
                report(&r, o, &mut err);
            }),
            "in g: (* n 2) (breakpoint 1)\n"
        );
        assert_eq!(
            String::from_utf8(err).unwrap(),
            "{\"code\":\"eval.div_by_zero\",\"message\":\"division by zero\",\"hint\":\"`bl` lists them\"}\n"
        );
        // Watch stops: a change, a push (no old value), and writes `eq` did not compare.
        let watched =
            |w: Value| one(json!({ "watch": w, "location": { "at": "in bump: (ref-set! 2 r)" } }));
        assert_eq!(
            watched(json!({ "id": 1, "target": "r", "old": "1", "new": "2" })),
            "watch 1 r: 1 -> 2\nin bump: (ref-set! 2 r)\n"
        );
        assert_eq!(
            watched(json!({ "id": 2, "target": "a", "index": 3, "new": "9" })),
            "watch 2 a[3]: -> 9\nin bump: (ref-set! 2 r)\n"
        );
        assert_eq!(
            watched(
                json!({ "id": 1, "target": "f", "old": "<fn>", "new": "<fn>",
                            "compared": false, "why": "no eq" })
            ),
            "watch 1 f: <fn> -> <fn> (no eq: every write stops)\nin bump: (ref-set! 2 r)\n"
        );
        assert_eq!(
            watched(
                json!({ "id": 1, "target": "t", "old": "(1 …)", "new": "(2 …)",
                            "compared": false, "why": "too large to compare" })
            ),
            "watch 1 t: (1 …) -> (2 …) (too large to compare)\nin bump: (ref-set! 2 r)\n"
        );
        assert_eq!(
            report(
                &json!({ "value": "1", "ended": true }),
                &mut Vec::new(),
                &mut Vec::new()
            ),
            Seen {
                ended: true,
                faulted: false
            }
        );
    }
}
