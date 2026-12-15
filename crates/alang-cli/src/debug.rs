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
an Array or element I / remove a watch), snapshot [NAME] (snapshot the session), snapshots, \
rewind NAME, fork NAME [LOCAL EXPR]… (a new session from a snapshot, with locals set), \
drop NAME, redefine NAME FILE [--commit] (run FILE's def for NAME in this session; --commit also \
updates the codebase), q (quit)";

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
    /// `snapshot [NAME]`: snapshots the paused session (named `s1`, `s2`, … if not given).
    Snapshot(Option<&'a str>),
    /// `snapshots`: the session's snapshots.
    Snapshots,
    /// `rewind NAME`: restores the session to snapshot `NAME`.
    Rewind(&'a str),
    /// `fork NAME [LOCAL EXPR]…`: a new session from snapshot `NAME`, with each `LOCAL` of the
    /// paused frame set to its `EXPR`; the REPL goes on in it.
    Fork {
        name: &'a str,
        set: Vec<(&'a str, &'a str)>,
    },
    /// `drop NAME`: drops snapshot `NAME`.
    Drop(&'a str),
    /// `redefine NAME FILE [--commit]`: the def form in `FILE` (relative to the cwd) replaces
    /// `NAME` for this session (`debug_redefine`); `--commit` also updates the codebase.
    Redefine {
        name: &'a str,
        file: &'a str,
        commit: bool,
    },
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

/// Splits `s` into the texts of its top-level s-expressions, as the reader reads them: lists
/// (`(…)`, `[…]`) nest, a string (`"…"`, `#x"…"`, `#f"…{…}…"`, where `{{` and `}}` are
/// braces) may hold spaces, parens and `\` escapes, `#\(` is a char, and `;` starts a comment
/// that runs to the end of the line. An error says what is unbalanced.
fn sexprs(s: &str) -> Result<Vec<&str>, String> {
    /// What the scanner is inside.
    enum In {
        /// A list, closed by this byte.
        List(u8),
        /// A string; `#f"…"` interpolates `{…}`.
        Str { interp: bool },
        /// Code interpolated into a `#f"…"` string, up to its `}`.
        Hole,
    }
    let b = s.as_bytes();
    let mut out = Vec::new();
    let mut stack: Vec<In> = Vec::new();
    // Where the top-level s-expression being scanned starts.
    let mut start: Option<usize> = None;
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        let depth = stack.len();
        if let Some(In::Str { interp }) = stack.last() {
            let interp = *interp;
            match c {
                b'\\' => i += 1,
                b'"' => {
                    stack.pop();
                }
                // A brace written twice is a brace.
                b'{' | b'}' if interp && b.get(i + 1) == Some(&c) => i += 1,
                b'{' if interp => stack.push(In::Hole),
                _ => {}
            }
        } else if c == b';' {
            // A comment ends an atom at the top level, and runs to the end of the line.
            if depth == 0
                && let Some(st) = start.take()
            {
                out.push(&s[st..i]);
            }
            i = s[i..].find('\n').map_or(s.len(), |n| i + n);
            continue;
        } else {
            // A delimiter ends an atom at the top level (`#x"…"` and `#f"…"` are one token).
            if depth == 0
                && let Some(st) = start
                && (c.is_ascii_whitespace()
                    || matches!(c, b'(' | b'[')
                    || (c == b'"' && !matches!(&s[st..i], "#f" | "#x")))
            {
                out.push(&s[st..i]);
                start = None;
            }
            if depth == 0 && start.is_none() && !c.is_ascii_whitespace() {
                start = Some(i);
            }
            match c {
                // `#\` and the char after it, which may be a delimiter.
                b'#' if b.get(i + 1) == Some(&b'\\') => {
                    i += 2;
                    i += s[i..].chars().next().map_or(0, char::len_utf8);
                    continue;
                }
                b'"' => stack.push(In::Str {
                    interp: s[..i].ends_with("#f"),
                }),
                b'(' => stack.push(In::List(b')')),
                b'[' => stack.push(In::List(b']')),
                b')' | b']' => match stack.last() {
                    Some(In::List(close)) if *close == c => {
                        stack.pop();
                    }
                    Some(In::List(close)) => {
                        let open = if *close == b')' { '(' } else { '[' };
                        return Err(format!("`{}` does not close `{open}`", c as char));
                    }
                    _ => return Err(format!("`{}` closes nothing", c as char)),
                },
                b'}' if matches!(stack.last(), Some(In::Hole)) => {
                    stack.pop();
                }
                _ => {}
            }
        }
        i += 1;
        // A list or string closing at the top level ends its s-expression.
        if depth > 0
            && stack.is_empty()
            && let Some(st) = start.take()
        {
            out.push(&s[st..i.min(s.len())]);
        }
    }
    match stack.last() {
        None => {
            out.extend(start.map(|st| &s[st..]));
            Ok(out)
        }
        Some(In::List(close)) => Err(format!("a list is not closed (no `{}`)", *close as char)),
        Some(_) => Err("a string is not closed".into()),
    }
}

/// `fork NAME [LOCAL EXPR]…`'s arguments.
fn fork_command(rest: &str) -> Result<Cmd<'_>, Vec<Diagnostic>> {
    const USAGE: &str = "`fork` takes a snapshot's name, then pairs of a local and an expression \
                         (`fork s1 x 5 y (list 1 2)`)";
    let (name, sets) = rest
        .split_once(char::is_whitespace)
        .map_or((rest, ""), |(n, s)| (n, s.trim()));
    if name.is_empty() {
        return Err(bad_command(USAGE.into()));
    }
    let parts = sexprs(sets).map_err(|e| bad_command(format!("`fork`: {e}")))?;
    if parts.len() % 2 != 0
        || parts
            .iter()
            .step_by(2)
            .any(|l| l.starts_with(['(', '[', '"', '#']))
    {
        return Err(bad_command(USAGE.into()));
    }
    let set: Vec<(&str, &str)> = parts.chunks(2).map(|p| (p[0], p[1])).collect();
    for (i, (local, _)) in set.iter().enumerate() {
        if set[..i].iter().any(|(l, _)| l == local) {
            return Err(bad_command(format!("`fork` sets `{local}` twice")));
        }
    }
    Ok(Cmd::Fork { name, set })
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
    // The one snapshot name `cmd` takes.
    let name = || match rest.split_whitespace().collect::<Vec<_>>()[..] {
        [name] => Ok(name),
        _ => Err(bad_command(format!("`{cmd}` takes a snapshot's name"))),
    };
    match cmd {
        "s" => bare(Cmd::Step("step")),
        "n" => bare(Cmd::Step("next")),
        "f" => bare(Cmd::Step("finish")),
        "c" => bare(Cmd::Step("continue")),
        "bt" => bare(Cmd::Frames),
        "bl" => bare(Cmd::Breaks),
        "q" => bare(Cmd::Quit),
        "snapshots" => bare(Cmd::Snapshots),
        "snapshot" if rest.is_empty() => Ok(Cmd::Snapshot(None)),
        "snapshot" => name().map(|n| Cmd::Snapshot(Some(n))),
        "rewind" => name().map(Cmd::Rewind),
        "drop" => name().map(Cmd::Drop),
        "fork" => fork_command(rest),
        "redefine" => {
            let words: Vec<&str> = rest.split_whitespace().collect();
            let commit = words.contains(&"--commit");
            match words[..] {
                [name, file] | [name, file, "--commit"]
                    if !name.starts_with("--") && !file.starts_with("--") =>
                {
                    Ok(Cmd::Redefine { name, file, commit })
                }
                _ => Err(bad_command(
                    "`redefine` takes a name and a file holding its new def form, then \
                     optionally `--commit` (`redefine f new.al --commit`)"
                        .into(),
                )),
            }
        }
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
/// still there to inspect; anything else getting it means the session has ended, unless
/// `ask_first` says to ask the server.
pub(crate) fn gone(cmd: &Cmd, inspect_only: bool, ds: &[Diagnostic]) -> bool {
    ds.iter().any(|d| match d.code.as_str() {
        "debug.stale" | "debug.no_session" => true,
        "debug.ended" => !(inspect_only && matches!(cmd, Cmd::Step(_))),
        _ => false,
    })
}

/// Whether a `debug.ended` from `cmd` may not mean the session has gone, so the REPL asks the
/// server (`Repl::open`) before it stops: when the session's program has ended but its
/// snapshots keep it open (`finished`: calls that need a live run get `debug.ended`), and for a
/// `fork`, whose `debug.ended` may be the new session's (it ended while an override ran).
pub(crate) fn ask_first(cmd: &Cmd, finished: bool, ds: &[Diagnostic]) -> bool {
    (finished || matches!(cmd, Cmd::Fork { .. })) && ds.iter().any(|d| d.code == "debug.ended")
}

/// A tool's text, reworded where it names a tool rather than a REPL command.
fn reword(s: &mut String) {
    const WORDS: [(&str, &str); 18] = [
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
        ("`debug_rewind {session, snapshot}`", "`rewind NAME`"),
        ("`debug_drop {session, snapshot}`", "`drop NAME`"),
        ("`debug_snapshots`", "`snapshots`"),
        ("`debug_snapshot`", "`snapshot`"),
        ("`debug_rewind`", "`rewind NAME`"),
        ("`debug_drop`", "`drop NAME`"),
        ("`debug_fork`", "`fork NAME`"),
        ("`debug_redefine`", "`redefine NAME FILE`"),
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
    /// The session is gone (not when its snapshots keep it open: `kept`).
    pub ended: bool,
    /// The run ended with a fault.
    pub faulted: bool,
    /// The program ended, but the session holds snapshots to rewind to, so it stays open.
    pub kept: bool,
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
    let snapshots: Vec<&str> = r["snapshots"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect();
    let ended = r["ended"].as_bool().unwrap_or(false);
    let mut seen = Seen {
        ended: ended && snapshots.is_empty(),
        faulted: false,
        kept: ended && !snapshots.is_empty(),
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
    if seen.kept {
        lines.push(format!(
            "snapshots: {} (rewind NAME to go back)",
            snapshots.join(", ")
        ));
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

/// `N task` or `N tasks`.
fn tasks(n: &Value) -> String {
    match n.as_u64() {
        Some(1) => "1 task".into(),
        _ => format!("{n} tasks"),
    }
}

/// Writes `debug_snapshots`: `NAME: step N, T tasks, K io since` per snapshot (`no snapshots`
/// for none), then `diverged` if the session has.
fn snapshot_list(v: &Value, out: &mut dyn Write) {
    let list = v["snapshots"]
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_default();
    if list.is_empty() {
        let _ = writeln!(out, "no snapshots");
    }
    for s in list {
        let _ = writeln!(
            out,
            "{}: step {}, {}, {} io since",
            s["name"].as_str().unwrap_or_default(),
            s["steps"],
            tasks(&s["tasks"]),
            s["io_since"]
        );
    }
    if v["diverged"] == true {
        let _ = writeln!(out, "diverged");
    }
}

/// For a `debug_rewind` or `debug_fork` reply that has diverged, the io since snapshot `name`
/// on one line: `diverged: io since NAME: print ×2, write-file out.txt`.
fn diverged_line(name: &str, r: &Value) -> Option<String> {
    if r["diverged"] != true {
        return None;
    }
    let mut ops: Vec<String> = r["io"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|o| {
            let mut op = o["op"].as_str().unwrap_or_default().to_string();
            if let Some(t) = o["target"].as_str() {
                op.push_str(&format!(" {t}"));
            }
            if let Some(n) = o["count"].as_u64() {
                op.push_str(&format!(" ×{n}"));
            }
            op
        })
        .collect();
    match r["io_dropped"].as_u64() {
        Some(n) if ops.is_empty() => ops.push(format!("{n} operations (not listed)")),
        Some(n) => ops.push(format!("and {n} more not listed")),
        None => {}
    }
    Some(format!("diverged: io since {name}: {}", ops.join(", ")))
}

/// Writes `debug_redefine`'s reply (B14): `redefined NAME: #OLD -> #NEW`, where `OLD` is the
/// code the session's calls were redirected from (the redirect to the new code's `from`: the
/// code the session started with, also after earlier redefinitions), or `redefined NAME: back
/// to #OLD` when the redirect is removed. Then, indented, `also names: …` for the other names
/// sharing the old code, `breakpoint N moved` / `breakpoint N orphaned here: WHY`, and
/// `(applies at the next rewind)` when the paused run did not take it. A commit's update is
/// printed as `alang update` prints it, and a refused commit's errors are written to `err`,
/// except a stale session's (`debug.stale`: the codebase changed meanwhile), which are given
/// back for the REPL to end on, as any call's `debug.stale`.
fn redefined(r: &Value, out: &mut dyn Write, err: &mut dyn Write) -> Result<(), Vec<Diagnostic>> {
    let name = r["name"].as_str().unwrap_or_default();
    let new = r["hash"].as_str().unwrap_or_default();
    let list = |v: &Value| v.as_array().cloned().unwrap_or_default();
    let names: Vec<&str> = r["names"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect();
    let mut lines = vec![if r["removed"] == true {
        format!("redefined {name}: back to {new}")
    } else {
        // Two definitions redefined to the same code share a `to`: the one by a name of this
        // definition's is its redirect.
        let to_new: Vec<Value> = list(&r["redirects"])
            .into_iter()
            .filter(|d| d["to"] == new)
            .collect();
        let ours = |d: &&Value| {
            d["name"]
                .as_str()
                .is_some_and(|n| n == name || names.contains(&n))
        };
        let from = to_new
            .iter()
            .find(ours)
            .or(to_new.first())
            .and_then(|d| d["from"].as_str());
        match from {
            Some(old) => format!("redefined {name}: {old} -> {new}"),
            None => format!("redefined {name}: {new}"),
        }
    }];
    let others: Vec<&str> = names.iter().copied().filter(|n| *n != name).collect();
    if !others.is_empty() {
        lines.push(format!("  also names: {}", others.join(", ")));
    }
    for id in list(&r["breakpoints"]["moved"]) {
        lines.push(format!("  breakpoint {id} moved"));
    }
    for b in list(&r["breakpoints"]["orphaned"]) {
        lines.push(format!(
            "  breakpoint {} orphaned here: {}",
            b["id"],
            b["why"].as_str().unwrap_or_default()
        ));
    }
    if r["live"] != true {
        lines.push("  (applies at the next rewind)".into());
    }
    if let Some(u) = r.get("commit") {
        lines.extend(crate::render::update_lines(
            &crate::render::update_report_of(u),
        ));
    }
    for l in lines {
        let _ = writeln!(out, "{l}");
    }
    let _ = out.flush();
    let refused: Vec<Diagnostic> = list(&r["commit_refused"])
        .into_iter()
        .map(|d| {
            serde_json::from_value(d.clone()).unwrap_or_else(|_| {
                Diagnostic::new(
                    "internal",
                    format!("a commit error is not a diagnostic: {d}"),
                )
            })
        })
        .collect();
    if refused.iter().any(|d| d.code == "debug.stale") {
        return Err(refused);
    }
    write_diagnostics(&for_cli(refused), err);
    let _ = err.flush();
    Ok(())
}

/// A REPL on a session, and on each fork it switches to.
struct Repl {
    w: Worker,
    /// The session the commands go to: the one started, or the last fork.
    session: u64,
    /// The sessions forked from, still open (as far as the REPL knows) until it quits.
    parents: Vec<u64>,
    /// The session is gone (its program finished, a final fault ended it outright, or it went
    /// idle, stale or was evicted).
    ended: bool,
    /// The last run's fault (a rewind or fork replaces it), inspected or not: the REPL exits
    /// with 1.
    faulted: bool,
    /// The program ended, but the session holds snapshots, so it stays open for `rewind`.
    finished: bool,
}

impl Repl {
    fn call(&self, tool: &'static str, input: Value) -> Reply {
        self.w
            .call_blocking(move |st| alang_mcp::tools::dispatch(st, tool, input))
    }

    fn seen(&mut self, s: Seen) {
        self.ended |= s.ended;
        self.faulted |= s.faulted;
        self.finished = s.kept;
    }

    /// A stop of a run that replaced the current one (a rewind, or a fork's start): its state
    /// is the new run's alone.
    fn restarted(&mut self, s: Seen) {
        (self.ended, self.faulted, self.finished) = (s.ended, s.faulted, s.kept);
    }

    /// Whether the session is still open, as the server says.
    fn open(&self) -> bool {
        self.call("debug_snapshots", json!({ "session": self.session }))
            .is_ok()
    }

    /// Ends the sessions the REPL forked from, which no one else knows of. Errors are
    /// ignored: such a session may have gone already (finished, idle or evicted).
    fn end_parents(&mut self) {
        for id in std::mem::take(&mut self.parents) {
            let _ = self.call("debug_end", json!({ "session": id }));
        }
    }

    /// Runs one command. Returns whether the REPL should stop.
    fn command(&mut self, cmd: &Cmd) -> Result<bool, Vec<Diagnostic>> {
        let (session, out) = (self.session, &mut std::io::stdout());
        match *cmd {
            Cmd::Snapshot(name) => {
                let mut input = json!({ "session": session });
                if let Some(n) = name {
                    input["name"] = json!(n);
                }
                let r = self.call("debug_snapshot", input)?;
                let _ = writeln!(
                    out,
                    "snapshot {} (step {}, {})",
                    r["snapshot"].as_str().unwrap_or_default(),
                    r["steps"],
                    tasks(&r["tasks"])
                );
            }
            Cmd::Snapshots => snapshot_list(
                &self.call("debug_snapshots", json!({ "session": session }))?,
                out,
            ),
            Cmd::Rewind(name) => {
                let r = self.call(
                    "debug_rewind",
                    json!({ "session": session, "snapshot": name }),
                )?;
                let _ = writeln!(out, "rewound to {name}");
                if let Some(l) = diverged_line(name, &r) {
                    let _ = writeln!(out, "{l}");
                }
                let s = report(&r, out, &mut std::io::stderr());
                self.restarted(s);
            }
            Cmd::Fork { name, ref set } => {
                let mut input = json!({ "session": session, "snapshot": name });
                if !set.is_empty() {
                    input["set"] = set
                        .iter()
                        .map(|&(l, e)| (l.to_string(), json!(e)))
                        .collect();
                }
                let r = self.call("debug_fork", input)?;
                let fork = r["session"].as_u64().unwrap_or_default();
                self.parents.push(session);
                self.session = fork;
                let _ = writeln!(out, "session {fork} (fork of {session} at {name})");
                for (local, _) in set {
                    let _ = writeln!(
                        out,
                        "set {local} = {}",
                        r["set"][local].as_str().unwrap_or_default()
                    );
                }
                if let Some(l) = diverged_line(name, &r) {
                    let _ = writeln!(out, "{l}");
                }
                let s = report(&r, out, &mut std::io::stderr());
                self.restarted(s);
            }
            Cmd::Drop(name) => {
                let r = self.call(
                    "debug_drop",
                    json!({ "session": session, "snapshot": name }),
                )?;
                if r["dropped"] == true {
                    let _ = writeln!(out, "dropped {name}");
                } else {
                    let _ = writeln!(out, "no snapshot {name}");
                }
                // A session whose program ended ends with its last snapshot.
                if self.finished && !self.open() {
                    let _ = writeln!(
                        out,
                        "session {session} has ended: its program finished and it has no \
                         snapshots left"
                    );
                    self.ended = true;
                }
            }
            Cmd::Redefine { name, file, commit } => {
                let source = std::fs::read_to_string(file).map_err(|e| {
                    vec![Diagnostic::new(
                        "cli.read",
                        format!("cannot read `{file}`: {e}"),
                    )]
                })?;
                let mut input = json!({ "session": session, "name": name, "source": source });
                if commit {
                    input["commit"] = json!(true);
                    // The commit's `update` reply is read back into a report
                    // (`render::update_report_of`), which needs whole hashes; the lines
                    // print `#xxxxxxxx` as `alang update` does.
                    input["full_hashes"] = json!(true);
                }
                redefined(
                    &self.call("debug_redefine", input)?,
                    out,
                    &mut std::io::stderr(),
                )?;
            }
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
/// Exits with 1 if the last run faulted (a final fault, inspected afterwards or not; a rewind
/// or fork replaces it), if the session could not start, if stdin could not be read, or if the
/// session vanished; the program's `exit n` is shown, not passed on. Sessions forked from end
/// with the REPL.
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
        parents: Vec::new(),
        ended: false,
        faulted: false,
        finished: false,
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
                && !(ask_first(&cmd, repl.finished, ds) && repl.open())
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
    repl.end_parents();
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
    fn snapshot_commands_parse() {
        assert_eq!(parse_command("snapshot").unwrap(), Cmd::Snapshot(None));
        assert_eq!(
            parse_command("snapshot a").unwrap(),
            Cmd::Snapshot(Some("a"))
        );
        assert_eq!(parse_command("snapshots").unwrap(), Cmd::Snapshots);
        assert_eq!(parse_command("rewind a").unwrap(), Cmd::Rewind("a"));
        assert_eq!(parse_command("drop  a").unwrap(), Cmd::Drop("a"));
        let fork = |name, set| Cmd::Fork { name, set };
        assert_eq!(parse_command("fork a").unwrap(), fork("a", vec![]));
        assert_eq!(
            parse_command("fork a x 5 y (list 1 2)").unwrap(),
            fork("a", vec![("x", "5"), ("y", "(list 1 2)")])
        );
        // A string may hold spaces, parens and escaped quotes; `#\(` is a char.
        assert_eq!(
            parse_command(r#"fork s2 s (concat "a (b" " \")") c #\("#).unwrap(),
            fork(
                "s2",
                vec![("s", r#"(concat "a (b" " \")")"#), ("c", r"#\(")]
            )
        );
        assert_eq!(
            parse_command(r#"fork a s #f"n = {(show (+ n 1))} )" t "x y""#).unwrap(),
            fork(
                "a",
                vec![("s", r#"#f"n = {(show (+ n 1))} )""#), ("t", r#""x y""#)]
            )
        );
        assert_eq!(
            parse_command("fork a x 5 ; x was 4").unwrap(),
            fork("a", vec![("x", "5")])
        );
        for bad in [
            "snapshot a b",
            "snapshots a",
            "rewind",
            "rewind a b",
            "drop",
            "drop a b",
            "fork",
            "fork a x",
            "fork a x 5 y",
            "fork a (x) 5",
            "fork a x (+ 1",
            "fork a x 1)",
            r#"fork a x "open"#,
            "fork a x 1 x 2",
        ] {
            let e = parse_command(bad).unwrap_err();
            assert_eq!(e[0].code, "cli.debug_command", "{bad}");
            assert_eq!(e[0].hint.as_deref(), Some(COMMANDS), "{bad}");
        }
    }

    #[test]
    fn redefine_commands_parse() {
        let redefine = |name, file, commit| Cmd::Redefine { name, file, commit };
        assert_eq!(
            parse_command("redefine f new.al").unwrap(),
            redefine("f", "new.al", false)
        );
        assert_eq!(
            parse_command("redefine f new.al --commit").unwrap(),
            redefine("f", "new.al", true)
        );
        assert_eq!(
            parse_command("redefine  lib.std.int.abs  ../a.al").unwrap(),
            redefine("lib.std.int.abs", "../a.al", false)
        );
        for bad in [
            "redefine",
            "redefine f",
            "redefine f a.al b.al",
            "redefine f a.al --commit --commit",
            "redefine f a.al --keep",
            "redefine f --commit",
        ] {
            let e = parse_command(bad).unwrap_err();
            assert_eq!(e[0].code, "cli.debug_command", "{bad}");
            assert_eq!(e[0].hint.as_deref(), Some(COMMANDS), "{bad}");
        }
    }

    #[test]
    fn sexprs_split_at_top_level() {
        assert_eq!(sexprs("").unwrap(), Vec::<&str>::new());
        assert_eq!(sexprs("  a  b ").unwrap(), ["a", "b"]);
        assert_eq!(
            sexprs("(a (b))(c) d[e]").unwrap(),
            ["(a (b))", "(c)", "d", "[e]"]
        );
        assert_eq!(sexprs(r#"x"y z"w"#).unwrap(), ["x", r#""y z""#, "w"]);
        assert_eq!(sexprs(r#"#x"00ff" 1"#).unwrap(), [r#"#x"00ff""#, "1"]);
        assert_eq!(
            sexprs(r"#\space #\) (f #\()").unwrap(),
            [r"#\space", r"#\)", r"(f #\()"]
        );
        assert_eq!(sexprs(r#""a\\" b"#).unwrap(), [r#""a\\""#, "b"]);
        assert_eq!(
            sexprs(r#"#f"{(g "}")}" 2"#).unwrap(),
            [r#"#f"{(g "}")}""#, "2"]
        );
        // `{{` and `}}` are braces in `#f"…"`, not a hole.
        assert_eq!(
            sexprs(r#"#f"{{ " }}" 1"#),
            Err("a string is not closed".into())
        );
        assert_eq!(
            sexprs(r#"#f"{{(}} {(g "}")}" 1"#).unwrap(),
            [r#"#f"{{(}} {(g "}")}""#, "1"]
        );
        // `;` starts a comment, to the end of the line.
        assert_eq!(
            sexprs("a (b ;c)\n d) e;f g").unwrap(),
            ["a", "(b ;c)\n d)", "e"]
        );
        assert_eq!(sexprs(r#""a;b" ; (c"#).unwrap(), [r#""a;b""#]);
        assert_eq!(sexprs("(a]"), Err("`]` does not close `(`".into()));
        assert_eq!(sexprs(")"), Err("`)` closes nothing".into()));
        assert!(sexprs("(a").is_err());
        assert!(sexprs(r#""a"#).is_err());
    }

    #[test]
    fn snapshots_and_divergence_render() {
        let v = json!({ "snapshots": [
            { "name": "s1", "steps": 0, "tasks": 1, "io_since": 3 },
            { "name": "mid", "steps": 12, "tasks": 2, "io_since": 0 },
        ], "diverged": true });
        assert_eq!(
            text(|o| snapshot_list(&v, o)),
            "s1: step 0, 1 task, 3 io since\nmid: step 12, 2 tasks, 0 io since\ndiverged\n"
        );
        let v = json!({ "snapshots": [], "diverged": false });
        assert_eq!(text(|o| snapshot_list(&v, o)), "no snapshots\n");
        let r = json!({ "diverged": true, "io": [
            { "kind": "console", "op": "print", "write": true, "count": 2 },
            { "kind": "file", "op": "write-file", "target": "out.txt", "write": true },
            { "kind": "network", "op": "tcp-write", "target": "1.2.3.4:80", "write": true,
              "count": 3 },
        ] });
        assert_eq!(
            diverged_line("s1", &r).unwrap(),
            "diverged: io since s1: print ×2, write-file out.txt, tcp-write 1.2.3.4:80 ×3"
        );
        let r = json!({ "diverged": true, "io": [{ "kind": "console", "op": "print",
            "write": true }], "io_dropped": 7 });
        assert_eq!(
            diverged_line("a", &r).unwrap(),
            "diverged: io since a: print, and 7 more not listed"
        );
        assert_eq!(diverged_line("a", &json!({})), None);
        let r = json!({ "diverged": true, "io": [], "io_dropped": 1200 });
        assert_eq!(
            diverged_line("a", &r).unwrap(),
            "diverged: io since a: 1200 operations (not listed)"
        );
    }

    #[test]
    fn an_end_with_snapshots_keeps_the_session() {
        let mut out = Vec::new();
        let s = report(
            &json!({ "value": "12", "ended": true, "snapshots": ["s1", "s2"] }),
            &mut out,
            &mut Vec::new(),
        );
        assert_eq!(
            s,
            Seen {
                ended: false,
                faulted: false,
                kept: true
            }
        );
        assert_eq!(
            String::from_utf8(out).unwrap(),
            "=> 12\nsnapshots: s1, s2 (rewind NAME to go back)\n"
        );
    }

    #[test]
    fn snapshot_hints_name_repl_commands() {
        let ds = for_cli(vec![
            Diagnostic::new(
                "debug.ended",
                "debug session 1 has ended: its program finished",
            )
            .hint("rewind with `debug_rewind {session, snapshot}` (snapshots: s1)"),
            Diagnostic::new("debug.snapshot_cap", "m")
                .hint("drop one with `debug_drop {session, snapshot}`"),
            Diagnostic::new(
                "m",
                "`debug_snapshots`, `debug_snapshot`, `debug_rewind`, `debug_drop`, `debug_fork`",
            ),
        ]);
        assert_eq!(
            ds[0].hint.as_deref(),
            Some("rewind with `rewind NAME` (snapshots: s1)")
        );
        assert_eq!(ds[1].hint.as_deref(), Some("drop one with `drop NAME`"));
        assert_eq!(
            ds[2].message,
            "`snapshots`, `snapshot`, `rewind NAME`, `drop NAME`, `fork NAME`"
        );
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
        // A fork's `debug.ended` may be the new session's (a fork that ended while an override
        // ran) or this one's (it was retired): the REPL asks the server first, as it does when
        // a session whose program ended is kept by its snapshots.
        let fork = Cmd::Fork {
            name: "s1",
            set: vec![],
        };
        assert!(gone(&fork, false, &d("debug.ended")));
        assert!(gone(&fork, false, &d("debug.no_session")));
        assert!(ask_first(&fork, false, &d("debug.ended")));
        assert!(!ask_first(&fork, false, &d("debug.no_session")));
        assert!(!ask_first(&bt, false, &d("debug.ended")));
        assert!(ask_first(&bt, true, &d("debug.ended")));
        assert!(!ask_first(&bt, true, &d("debug.stale")));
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

    /// `redefine`'s lines (B14): the old and new code, the other names, the breakpoints, and
    /// whether it is live; a redefine back to the stored code; a commit as `alang update`
    /// prints it, and a refused one as diagnostics.
    #[test]
    fn redefines_render() {
        let both = |r: Value| {
            let (mut out, mut err) = (Vec::new(), Vec::new());
            // A stale refusal's errors are the caller's to print.
            if let Err(ds) = redefined(&r, &mut out, &mut err) {
                write_diagnostics(&ds, &mut err);
            }
            (
                String::from_utf8(out).unwrap(),
                String::from_utf8(err).unwrap(),
            )
        };
        let r = json!({
            "name": "my-abs", "hash": "#cdcdcdcd", "names": ["lib.std.int.abs", "my-abs"],
            "type": "(-> Int (! [] Int))",
            // `g` was redefined to the same code: its redirect shares the `to`.
            "redirects": [
                { "name": "g", "from": "#01010101", "to": "#cdcdcdcd" },
                { "name": "lib.std.int.abs", "from": "#abababab", "to": "#cdcdcdcd" },
            ],
            "breakpoints": { "moved": [1, 3], "orphaned": [{ "id": 2, "why": "no path" }] },
            "live": false, "ended": true,
        });
        assert_eq!(
            both(r),
            (
                "redefined my-abs: #abababab -> #cdcdcdcd\n  also names: lib.std.int.abs\n  \
                 breakpoint 1 moved\n  breakpoint 3 moved\n  breakpoint 2 orphaned here: no \
                 path\n  (applies at the next rewind)\n"
                    .into(),
                String::new()
            )
        );
        // Back to the code the session started with: `hash` is that code's.
        let r = json!({ "name": "f", "hash": "#abababab:1", "names": ["f"], "type": "Int",
            "redirects": [], "removed": true, "live": true, "location": {} });
        assert_eq!(
            both(r),
            ("redefined f: back to #abababab:1\n".into(), String::new())
        );
        // A commit prints what `alang update` prints.
        let hash = |b: u8| alang_store::Hash([b; 32]).to_string();
        let r = json!({ "name": "f", "hash": "#cdcdcdcd", "names": ["f"], "type": "Int",
            "redirects": [{ "name": "f", "from": "#abababab", "to": "#cdcdcdcd" }],
            "live": true, "commit": { "moved": [
                { "kind": "term", "name": "f", "old": hash(0xab), "new": hash(0xcd) },
            ], "todo": [], "checks": [] } });
        assert_eq!(
            both(r),
            (
                "redefined f: #abababab -> #cdcdcdcd\nmoved term f abababab -> cdcdcdcd\n".into(),
                String::new()
            )
        );
        // A refused commit: its diagnostics, reworded for the REPL.
        let r = json!({ "name": "f", "hash": "#cdcdcdcd", "names": ["f"], "type": "Int",
            "redirects": [{ "name": "f", "from": "#abababab", "to": "#cdcdcdcd" }],
            "live": true, "commit_refused": [
                { "code": "store.read_only", "message": "read-only", "hint": "see `debug_redefine`" },
            ] });
        let (out, err) = both(r);
        assert_eq!(out, "redefined f: #abababab -> #cdcdcdcd\n");
        let d: Diagnostic = serde_json::from_str(err.trim()).unwrap();
        assert_eq!(d.code, "store.read_only");
        assert_eq!(d.hint.as_deref(), Some("see `redefine NAME FILE`"));
        // A stale session's refusal is given back, unwritten: the REPL ends on it (`gone`).
        let r = json!({ "name": "f", "hash": "#cdcdcdcd", "names": ["f"], "type": "Int",
            "redirects": [], "live": true, "commit_refused": [
                { "code": "debug.stale", "message": "changed", "hint": "h" },
            ] });
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let ds = redefined(&r, &mut out, &mut err).unwrap_err();
        assert!(err.is_empty());
        let cmd = Cmd::Redefine {
            name: "f",
            file: "f.al",
            commit: true,
        };
        assert!(gone(&cmd, false, &ds));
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
                faulted: true,
                kept: false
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
                faulted: false,
                kept: false
            }
        );
    }
}
