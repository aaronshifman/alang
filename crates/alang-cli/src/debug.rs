//! `alang debug`: a line-oriented REPL over a paused debug session (debugger spec §4). It is a
//! thin client over the `debug_*` MCP tools, called through `tools::dispatch` on one worker that
//! stays open for the whole REPL; behaviour is the tools'.

use std::io::{BufRead, IsTerminal, Write};
use std::path::PathBuf;
use std::process::ExitCode;

use alang_mcp::{Reply, Worker};
use alang_syntax::Diagnostic;
use serde_json::{Value, json};

use crate::{ERROR, open_existing, print_diagnostics};

/// What the REPL takes, for the hint on a command it does not know.
const COMMANDS: &str = "commands: s (step), n (next), f (finish), c (continue), b PATH / \
b -ID (set / remove a breakpoint), bt (frames), p EXPR / p@K EXPR (evaluate in frame 0 / K), \
q (quit)";

/// One REPL command.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Cmd<'a> {
    /// `s`, `n`, `f`, `c`: `debug_step` with this mode.
    Step(&'static str),
    Frames,
    /// `b PATH`: a breakpoint at a definition's node path (a bare name: its entry).
    Break(&'a str),
    /// `b -ID`: removes breakpoint `ID`.
    Unbreak(u32),
    Eval {
        frame: usize,
        expr: &'a str,
    },
    Quit,
}

/// A command the REPL does not understand.
fn bad_command(message: String) -> Vec<Diagnostic> {
    vec![Diagnostic::new("cli.debug_command", message).hint(COMMANDS)]
}

/// Parses one non-empty, trimmed command line.
pub(crate) fn parse_command(line: &str) -> Result<Cmd<'_>, Vec<Diagnostic>> {
    // `p@K` may run straight into its expression: `p@0(g 1)`.
    if let Some(after) = line.strip_prefix("p@") {
        let digits = after.len() - after.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        let frame = after[..digits].parse().map_err(|_| {
            bad_command(format!("`{line}`: `p@` needs a frame number (`p@1 EXPR`)"))
        })?;
        let expr = after[digits..].trim();
        if expr.is_empty() {
            return Err(bad_command(format!("`p@{frame}` needs an expression")));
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
        "q" => bare(Cmd::Quit),
        "b" => {
            if let Some(id) = rest.strip_prefix('-') {
                return id.trim().parse().map(Cmd::Unbreak).map_err(|_| {
                    bad_command(format!(
                        "`b -{}`: remove a breakpoint by its id, the number `b` printed",
                        id.trim()
                    ))
                });
            }
            if rest.is_empty() || rest.contains(char::is_whitespace) {
                return Err(bad_command(
                    "`b` takes one path (`b -ID` removes a breakpoint)".into(),
                ));
            }
            Ok(Cmd::Break(rest))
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

/// The tools' diagnostics, reworded where they name a tool rather than a REPL command.
pub(crate) fn for_cli(mut ds: Vec<Diagnostic>) -> Vec<Diagnostic> {
    const WORDS: [(&str, &str); 6] = [
        (
            "start a new one with `debug_start`",
            "run `alang debug` again",
        ),
        (
            "start a new session with `debug_start`",
            "run `alang debug` again",
        ),
        ("`debug_frames`", "`bt`"),
        ("`debug_eval`", "`p`"),
        ("`debug_end`", "`q`"),
        ("`debug_start`", "`alang debug`"),
    ];
    let reword = |s: &mut String| {
        for (from, to) in WORDS {
            if s.contains(from) {
                *s = s.replace(from, to);
            }
        }
    };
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

/// Writes a stop (after the program's output): its location (`returned V` first after a
/// `finish`), `=> V`, `exit N`, or `error[CODE]: MESSAGE` with the location and the callers.
pub(crate) fn report(r: &Value, out: &mut dyn Write, err: &mut dyn Write) -> Seen {
    if let Some(s) = r["stdout"].as_str() {
        program_output(s, out);
    }
    if let Some(s) = r["stderr"].as_str() {
        program_output(s, err);
    }
    let mut lines: Vec<String> = Vec::new();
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
        lines.extend(at(&r["location"]));
    }
    for l in lines {
        let _ = writeln!(out, "{l}");
    }
    let _ = out.flush();
    seen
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
            Cmd::Break(path) => {
                let r = self.call("debug_break", json!({ "path": path }))?;
                let _ = writeln!(out, "breakpoint {} at {}", r["id"], path);
            }
            Cmd::Unbreak(id) => {
                self.call("debug_unbreak", json!({ "id": id }))?;
                let _ = writeln!(out, "removed breakpoint {id}");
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

/// `alang debug`: starts a session on `target` (`{expr}` or `{replay}`), prints where it
/// paused, then runs commands from stdin until `q`, the end of input, or the session ending.
/// Exits with 1 if the run faulted (a final fault, inspected afterwards or not), if the session
/// could not start, or if stdin could not be read; the program's `exit n` is shown, not passed
/// on.
pub(crate) fn run(
    codebase: PathBuf,
    mut target: Value,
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
        assert_eq!(parse_command("b geo.area").unwrap(), Cmd::Break("geo.area"));
        assert_eq!(
            parse_command("b f/body/fn-body/then").unwrap(),
            Cmd::Break("f/body/fn-body/then")
        );
        assert_eq!(parse_command("b -2").unwrap(), Cmd::Unbreak(2));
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
            "p", "p@", "p@x y", "p@1", "s 1", "b", "b a b", "b -g", "frob", "bt x",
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
