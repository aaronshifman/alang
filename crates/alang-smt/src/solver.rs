//! The solver process (A11, A20): a long-lived z3 or cvc5 speaking SMT-LIB2 over pipes, one
//! self-contained `push`/`pop` query at a time, with a watchdog that kills it when it overruns.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

use crate::sexp::{self, Sexp};

/// Which solver a [`SolverSpec`] names; it decides the command line and the timeout option.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Flavour {
    Z3,
    Cvc5,
}

/// A solver executable and its flavour.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SolverSpec {
    pub path: PathBuf,
    pub flavour: Flavour,
}

impl SolverSpec {
    /// A20: `choice` overrides `ALANG_SMT`. Ok(None) for `none`; Err(why) when nothing usable.
    ///
    /// Unset (or empty) and `z3` mean `z3` on `PATH`, `cvc5` means `cvc5` on `PATH`, and an
    /// absolute path means that file. The flavour comes from `<path> --version`.
    pub fn resolve(choice: Option<&str>) -> Result<Option<SolverSpec>, String> {
        let env = std::env::var("ALANG_SMT").ok();
        let choice = choice.or(env.as_deref()).map(str::trim).unwrap_or("");
        let path = match choice {
            "none" => return Ok(None),
            "" | "z3" => on_path("z3")?,
            "cvc5" => on_path("cvc5")?,
            p if Path::new(p).is_absolute() => {
                let path = PathBuf::from(p);
                if !path.is_file() {
                    return Err(format!("ALANG_SMT={p} does not exist"));
                }
                path
            }
            other => {
                return Err(format!(
                    "ALANG_SMT={other} is not z3, cvc5, none or an absolute path"
                ));
            }
        };
        let out = Command::new(&path)
            .arg("--version")
            .stdin(Stdio::null())
            .stderr(Stdio::null())
            .output()
            .map_err(|e| format!("cannot run {}: {e}", path.display()))?;
        let flavour = flavour_of(&String::from_utf8_lossy(&out.stdout))
            .map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(Some(SolverSpec { path, flavour }))
    }
}

fn on_path(name: &str) -> Result<PathBuf, String> {
    std::env::var_os("PATH")
        .iter()
        .flat_map(std::env::split_paths)
        .map(|dir| dir.join(name))
        .find(|p| p.is_file())
        .ok_or_else(|| format!("{name} is not on PATH"))
}

/// The flavour named by a solver's `--version` output.
fn flavour_of(text: &str) -> Result<Flavour, String> {
    if text.contains("Z3") {
        Ok(Flavour::Z3)
    } else if text.contains("cvc5") {
        Ok(Flavour::Cvc5)
    } else {
        Err("not a supported solver".into())
    }
}

/// The command-line arguments for a flavour; cvc5 takes its per-query limit here (A11).
fn args(f: Flavour, budget_ms: u64) -> Vec<String> {
    match f {
        Flavour::Z3 => vec!["-in".into(), "-smt2".into()],
        Flavour::Cvc5 => vec![
            "--lang=smt2".into(),
            "--incremental".into(),
            "--produce-models".into(),
            format!("--tlimit-per={budget_ms}"),
        ],
    }
}

/// The solver's verdict on a query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answer {
    Sat,
    Unsat,
    /// The solver gave up, or something went wrong (`internal: …`).
    Unknown(String),
    Timeout,
}

/// One self-contained query (A11): declarations and assertions, and the terms whose values a
/// `sat` answer should report.
#[derive(Debug, Clone)]
pub struct Query {
    pub script: String,
    pub values: Vec<String>,
}

/// A query's outcome.
#[derive(Debug, Clone)]
pub struct Reply {
    pub answer: Answer,
    /// `(term value)` pairs' values, for `Sat` with values.
    pub values: Option<Vec<Sexp>>,
}

/// Why a batch of commands did not complete.
enum Fail {
    Timeout,
    Died,
    Error(String),
}

/// A running solver process.
struct Proc {
    child: Child,
    stdin: ChildStdin,
    out: Receiver<Sexp>,
    /// The cvc5 `--tlimit-per` it was started with (0 for z3).
    budget_ms: u64,
}

impl Proc {
    fn spawn(spec: &SolverSpec, budget_ms: u64) -> Result<Proc, String> {
        let mut child = Command::new(&spec.path)
            .args(args(spec.flavour, budget_ms))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("cannot start {}: {e}", spec.path.display()))?;
        let stdin = child.stdin.take().expect("piped stdin");
        let stdout = child.stdout.take().expect("piped stdout");
        let (tx, out) = mpsc::channel();
        std::thread::spawn(move || {
            let mut reader = BufReader::new(stdout);
            let mut buf = String::new();
            let mut line = String::new();
            loop {
                line.clear();
                let eof = !matches!(reader.read_line(&mut line), Ok(n) if n > 0);
                buf.push_str(&line);
                if eof {
                    // Terminate a trailing atom so it is read.
                    buf.push('\n');
                }
                loop {
                    match sexp::read(&buf) {
                        Ok(Some((e, rest))) => {
                            let used = buf.len() - rest.len();
                            buf.drain(..used);
                            if tx.send(e).is_err() {
                                return;
                            }
                        }
                        Ok(None) => break,
                        Err(m) => {
                            // Report it as an error and drop the offending text.
                            let _ = tx.send(Sexp::List(vec![
                                Sexp::Atom("error".into()),
                                Sexp::Str(format!("unparseable output: {m}")),
                            ]));
                            buf.clear();
                            break;
                        }
                    }
                }
                if eof {
                    return;
                }
            }
        });
        Ok(Proc {
            child,
            stdin,
            out,
            budget_ms,
        })
    }

    /// Sends `cmds` and a sync marker, and collects every response before the marker.
    fn exec(&mut self, cmds: &str, deadline: Instant) -> Result<Vec<Sexp>, Fail> {
        let text = format!("{cmds}\n(echo \"@sync\")\n");
        if self
            .stdin
            .write_all(text.as_bytes())
            .and_then(|()| self.stdin.flush())
            .is_err()
        {
            return Err(Fail::Died);
        }
        let mut got = Vec::new();
        let mut error = None;
        loop {
            let left = deadline.saturating_duration_since(Instant::now());
            let e = match self.out.recv_timeout(left) {
                Ok(e) => e,
                Err(RecvTimeoutError::Timeout) => return Err(Fail::Timeout),
                Err(RecvTimeoutError::Disconnected) => return Err(Fail::Died),
            };
            match &e {
                Sexp::Atom(a) | Sexp::Str(a) if a == "@sync" => break,
                Sexp::Atom(a) if a == "unsupported" => {
                    error.get_or_insert_with(|| "unsupported".to_string());
                }
                Sexp::List(items) if items.first().and_then(Sexp::atom) == Some("error") => {
                    let m = match items.get(1) {
                        Some(Sexp::Str(m)) => m.clone(),
                        Some(other) => other.to_string(),
                        None => "error".into(),
                    };
                    error.get_or_insert(m);
                }
                _ => got.push(e),
            }
        }
        match error {
            Some(m) => Err(Fail::Error(m)),
            None => Ok(got),
        }
    }

    fn kill(mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// How long the start-up handshake may take.
const START_TIMEOUT: Duration = Duration::from_secs(10);
/// The watchdog's slack beyond the solver's own timeout (A11).
const GRACE: Duration = Duration::from_millis(500);
/// How long follow-up commands (`get-value`, `get-info`, `pop`) may take.
const FOLLOW_UP: Duration = Duration::from_secs(2);
/// cvc5's per-check limit before any query has set one.
const DEFAULT_BUDGET_MS: u64 = 2000;

/// A long-lived solver process; it restarts itself after a kill, crash or error.
pub struct Solver {
    spec: SolverSpec,
    label: String,
    proc: Option<Proc>,
}

impl Solver {
    /// Spawns the solver and reads its name and version (A11). Err(why) when it can't start.
    pub fn start(spec: &SolverSpec) -> Result<Solver, String> {
        let mut proc = Proc::spawn(spec, DEFAULT_BUDGET_MS)?;
        let reply = proc.exec(
            "(set-option :print-success false)\n(get-info :name)\n(get-info :version)",
            Instant::now() + START_TIMEOUT,
        );
        let label = match reply {
            Ok(got) => label_of(&got),
            Err(Fail::Timeout) => Err("it did not answer".into()),
            Err(Fail::Died) => Err("it exited".into()),
            Err(Fail::Error(m)) => Err(m),
        };
        match label {
            Ok(label) => Ok(Solver {
                spec: spec.clone(),
                label,
                proc: Some(proc),
            }),
            Err(why) => {
                proc.kill();
                Err(format!("cannot start {}: {why}", spec.path.display()))
            }
        }
    }

    /// `z3 5.4.1`.
    pub fn label(&self) -> &str {
        &self.label
    }

    /// Runs `q` within `timeout`, restarting the process first if a previous query killed it.
    pub fn query(&mut self, q: &Query, timeout: Duration) -> Reply {
        let answer = |answer| Reply {
            answer,
            values: None,
        };
        let ms = (timeout.as_millis() as u64).max(1);
        // cvc5 takes its limit on the command line, so a different budget needs a new process.
        if self.spec.flavour == Flavour::Cvc5
            && self.proc.as_ref().is_some_and(|p| p.budget_ms != ms)
        {
            self.stop();
        }
        if self.proc.is_none() {
            match Proc::spawn(&self.spec, ms) {
                Ok(p) => self.proc = Some(p),
                Err(why) => return answer(Answer::Unknown(format!("internal: {why}"))),
            }
        }
        let timeout_opt = match self.spec.flavour {
            Flavour::Z3 => format!("(set-option :timeout {ms})\n"),
            Flavour::Cvc5 => String::new(),
        };
        let cmds = format!("(push 1)\n{}\n{timeout_opt}(check-sat)", q.script);
        let got = match self.run(&cmds, Instant::now() + timeout + GRACE) {
            Ok(got) => got,
            Err(a) => return answer(a),
        };
        let reply = match got.as_slice() {
            [Sexp::Atom(a)] if a == "sat" => {
                if q.values.is_empty() {
                    answer(Answer::Sat)
                } else {
                    match self.values(&q.values) {
                        Ok(values) => Reply {
                            answer: Answer::Sat,
                            values: Some(values),
                        },
                        Err(a) => return answer(a),
                    }
                }
            }
            [Sexp::Atom(a)] if a == "unsat" => answer(Answer::Unsat),
            [Sexp::Atom(a)] if a == "unknown" => {
                match self.run("(get-info :reason-unknown)", Instant::now() + FOLLOW_UP) {
                    Ok(got) => answer(unknown_reason(&got)),
                    Err(a) => return answer(a),
                }
            }
            _ => return answer(self.bad("check-sat", &got)),
        };
        match self.run("(pop 1)", Instant::now() + FOLLOW_UP) {
            Ok(_) => reply,
            Err(a) => answer(a),
        }
    }

    /// Runs commands on the live process; any failure kills it and becomes an answer.
    fn run(&mut self, cmds: &str, deadline: Instant) -> Result<Vec<Sexp>, Answer> {
        let proc = self.proc.as_mut().expect("a running solver");
        match proc.exec(cmds, deadline) {
            Ok(got) => Ok(got),
            Err(fail) => {
                self.stop();
                Err(match fail {
                    Fail::Timeout => Answer::Timeout,
                    Fail::Died => Answer::Unknown("internal: the solver died".into()),
                    Fail::Error(m) => Answer::Unknown(format!("internal: {m}")),
                })
            }
        }
    }

    /// The values of `terms` in the current model.
    fn values(&mut self, terms: &[String]) -> Result<Vec<Sexp>, Answer> {
        let got = self.run(
            &format!("(get-value ({}))", terms.join(" ")),
            Instant::now() + FOLLOW_UP,
        )?;
        let pairs = match got.as_slice() {
            [Sexp::List(pairs)] if pairs.len() == terms.len() => pairs,
            _ => return Err(self.bad("get-value", &got)),
        };
        let mut values = Vec::with_capacity(pairs.len());
        for pair in pairs {
            match pair {
                Sexp::List(tv) if tv.len() == 2 => values.push(tv[1].clone()),
                _ => return Err(self.bad("get-value", &got)),
            }
        }
        Ok(values)
    }

    /// Kills the process, if any; the next query starts a new one.
    fn stop(&mut self) {
        if let Some(p) = self.proc.take() {
            p.kill();
        }
    }

    /// An unparseable response:the process is in an unknown state, so it is replaced.
    fn bad(&mut self, what: &str, got: &[Sexp]) -> Answer {
        self.stop();
        let text: Vec<String> = got.iter().map(Sexp::to_string).collect();
        Answer::Unknown(format!(
            "internal: unexpected {what} response `{}`",
            text.join(" ")
        ))
    }
}

impl Drop for Solver {
    fn drop(&mut self) {
        self.stop();
    }
}

/// The value of an `(:key value)` info response.
fn info<'a>(got: &'a [Sexp], key: &str) -> Option<&'a Sexp> {
    got.iter().find_map(|e| match e {
        Sexp::List(kv) if kv.len() == 2 && kv[0].atom() == Some(key) => Some(&kv[1]),
        _ => None,
    })
}

fn text(e: &Sexp) -> String {
    match e {
        Sexp::Atom(s) | Sexp::Str(s) => s.clone(),
        other => other.to_string(),
    }
}

/// The solver label from the start-up `get-info` replies: `z3 5.4.1`.
fn label_of(got: &[Sexp]) -> Result<String, String> {
    let name = info(got, ":name").ok_or("no :name reply")?;
    let version = info(got, ":version").ok_or("no :version reply")?;
    let version = text(version);
    let first = version
        .split_whitespace()
        .next()
        .ok_or("an empty version")?;
    Ok(format!("{} {first}", text(name).to_lowercase()))
}

/// A11: a reason mentioning a timeout, cancellation or resource limit is a timeout.
fn unknown_reason(got: &[Sexp]) -> Answer {
    let reason = info(got, ":reason-unknown")
        .map(text)
        .unwrap_or_else(|| "no reason given".into());
    if ["timeout", "canceled", "resource"]
        .iter()
        .any(|w| reason.contains(w))
    {
        Answer::Timeout
    } else {
        Answer::Unknown(reason)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detects_the_flavour_from_version_text() {
        assert_eq!(flavour_of("This is cvc5 version 1.2.0"), Ok(Flavour::Cvc5));
        assert_eq!(flavour_of("Z3 version 5.4.1 - 64 bit"), Ok(Flavour::Z3));
        assert!(flavour_of("foo").is_err());
    }

    #[test]
    fn builds_each_flavours_arguments() {
        assert_eq!(args(Flavour::Z3, 100), ["-in", "-smt2"]);
        assert_eq!(
            args(Flavour::Cvc5, 1500),
            [
                "--lang=smt2",
                "--incremental",
                "--produce-models",
                "--tlimit-per=1500"
            ]
        );
    }

    #[test]
    fn labels_and_reasons_from_info_replies() {
        let read = |s: &str| sexp::read(s).unwrap().unwrap().0;
        let got = [
            read("(:name \"Z3\")"),
            read("(:version \"5.4.1 - build hashcode 145c\")"),
        ];
        assert_eq!(label_of(&got).unwrap(), "z3 5.4.1");
        let reason = |s: &str| unknown_reason(&[read(s)]);
        assert_eq!(reason("(:reason-unknown \"timeout\")"), Answer::Timeout);
        assert_eq!(reason("(:reason-unknown canceled)"), Answer::Timeout);
        assert_eq!(
            reason("(:reason-unknown \"(incomplete quantifiers)\")"),
            Answer::Unknown("(incomplete quantifiers)".into())
        );
    }
}
