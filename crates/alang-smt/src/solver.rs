//! The solver process (A11, A20): a long-lived z3 or cvc5 speaking SMT-LIB2 over pipes, one
//! self-contained query at a time (each ends with `(reset)`), with a watchdog that kills it
//! when it overruns.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::time::{Duration, Instant};

use crate::sexp::{Reader, Sexp};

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
    /// absolute path means that file. The flavour comes from `<path> --version`. Messages name
    /// where the value came from: `ALANG_SMT`, or the solver override.
    pub fn resolve(choice: Option<&str>) -> Result<Option<SolverSpec>, String> {
        let env = std::env::var("ALANG_SMT").ok();
        let setting = origin(choice, env.as_deref());
        let value = choice.or(env.as_deref()).unwrap_or("").trim();
        // Where a name looked up on `PATH` came from: a setting's value, or the default.
        let named = |name: &str| {
            if setting == DEFAULT_ORIGIN {
                setting.to_string()
            } else {
                format!("{setting}: {name}")
            }
        };
        let path = match value {
            "none" => return Ok(None),
            "" | "z3" => on_path("z3").map_err(|e| format!("{e} ({})", named("z3")))?,
            "cvc5" => on_path("cvc5").map_err(|e| format!("{e} ({})", named("cvc5")))?,
            p if Path::new(p).is_absolute() => {
                let path = PathBuf::from(p);
                if !path.is_file() {
                    return Err(format!("{setting} names {p}, which does not exist"));
                }
                path
            }
            other => {
                return Err(format!(
                    "{setting} is `{other}`, which is not z3, cvc5, none or an absolute path"
                ));
            }
        };
        let flavour = probe(&path, setting, VERSION_TIMEOUT)?;
        Ok(Some(SolverSpec { path, flavour }))
    }
}

/// How [`SolverSpec::resolve`]'s messages name where the solver came from when neither the
/// override nor `ALANG_SMT` (unset or blank) chose it.
const DEFAULT_ORIGIN: &str = "the default, as ALANG_SMT is unset";

/// Where `resolve`'s choice comes from: the override, `ALANG_SMT`, or the default.
fn origin(choice: Option<&str>, env: Option<&str>) -> &'static str {
    match (choice, env) {
        (Some(_), _) => "the solver override",
        (None, Some(v)) if !v.trim().is_empty() => "ALANG_SMT",
        _ => DEFAULT_ORIGIN,
    }
}

/// How long `<solver> --version` may take: a shim that resolves the real binary (mise, asdf)
/// can be slow, but not this slow.
const VERSION_TIMEOUT: Duration = Duration::from_secs(10);

/// The most bytes of a failed probe's stderr a message quotes.
const MAX_PROBE_STDERR: usize = 500;

/// The flavour `<path> --version` reports, waiting at most `timeout`. A failure names `setting`
/// and quotes the probe's stderr, which says why a shim could not run the solver.
fn probe(path: &Path, setting: &str, timeout: Duration) -> Result<Flavour, String> {
    let fail = |why: String| format!("{} (from {setting}): {why}", path.display());
    let mut child = Command::new(path)
        .arg("--version")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run {} (from {setting}): {e}", path.display()))?;
    // Read both pipes off this thread, so a full pipe never stalls the probe.
    // Read both pipes off this thread, so a full pipe never stalls the probe, and wait for
    // them no longer than the probe: a grandchild (behind a shim) may hold them open.
    let drain = |r: Option<Box<dyn std::io::Read + Send>>| {
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            if let Some(mut r) = r {
                let _ = r.read_to_end(&mut buf);
            }
            let _ = tx.send(String::from_utf8_lossy(&buf).into_owned());
        });
        rx
    };
    let out = drain(child.stdout.take().map(|r| Box::new(r) as _));
    let err = drain(child.stderr.take().map(|r| Box::new(r) as _));
    let deadline = Instant::now() + timeout;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if Instant::now() < deadline => std::thread::sleep(POLL),
            other => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(fail(match other {
                    Err(e) => format!("cannot wait for `--version`: {e}"),
                    _ => format!(
                        "`--version` did not answer within {} s",
                        timeout.as_secs_f64()
                    ),
                }));
            }
        }
    };
    let left = || {
        deadline
            .saturating_duration_since(Instant::now())
            .max(Duration::from_millis(200))
    };
    let stdout = out.recv_timeout(left()).unwrap_or_default();
    let stderr = err.recv_timeout(left()).unwrap_or_default();
    let quoted = || {
        let e = stderr.trim();
        if e.is_empty() {
            return String::new();
        }
        let mut end = e.len().min(MAX_PROBE_STDERR);
        while !e.is_char_boundary(end) {
            end -= 1;
        }
        let more = if end < e.len() { "…" } else { "" };
        format!("; its stderr: {}{more}", &e[..end])
    };
    match flavour_of(&stdout) {
        Ok(f) => Ok(f),
        Err(_) if !status.success() => {
            Err(fail(format!("`--version` failed ({status}){}", quoted())))
        }
        Err(e) => Err(fail(format!("{e}{}", quoted()))),
    }
}

/// The first file called `name` in a `PATH` directory.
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
    if text.contains("cvc5") {
        Ok(Flavour::Cvc5)
    } else if text.contains("Z3") {
        Ok(Flavour::Z3)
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
    /// The query was stopped by the caller's [`Stop`] before the solver answered.
    Cancelled,
}

/// A caller's request to stop: polled while a query waits, at least every [`POLL`]. Once it
/// returns `true`, the query in flight is abandoned (the process is killed) and answers
/// [`Answer::Cancelled`], as does every later query until it returns `false` again.
pub type Stop = Arc<dyn Fn() -> bool + Send + Sync>;

/// How often a waiting query polls its [`Stop`].
pub const POLL: Duration = Duration::from_millis(10);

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
    Cancelled,
    Died,
    Error(String),
}

/// `now + d`, or `None` (no deadline) when that is past what an `Instant` can hold.
fn deadline(d: Duration) -> Option<Instant> {
    Instant::now().checked_add(d)
}

/// A running solver process. Its stdin belongs to a writer thread and its stdout to a reader
/// thread, so `exec` only ever waits on a channel with a timeout: a solver that stops reading
/// or writing is caught by the watchdog, and killing the child unblocks both threads.
struct Proc {
    child: Child,
    input: Sender<String>,
    out: Receiver<Sexp>,
    /// The cvc5 `--tlimit-per` it was started with.
    budget_ms: u64,
}

impl Proc {
    /// Starts the solver and sets it up (A11): no `success` replies, then its name and
    /// version, returned as the label (`z3 5.4.1`).
    fn spawn(spec: &SolverSpec, budget_ms: u64) -> Result<(Proc, String), String> {
        let mut child = Command::new(&spec.path)
            .args(args(spec.flavour, budget_ms))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("cannot start {}: {e}", spec.path.display()))?;
        let stdin = child.stdin.take().expect("piped stdin");
        let stdout = child.stdout.take().expect("piped stdout");
        let (input, commands) = mpsc::channel::<String>();
        let (tx, out) = mpsc::channel();
        let threads = std::thread::Builder::new()
            .name("alang-smt-writer".into())
            .spawn(move || {
                let mut stdin = stdin;
                for text in commands {
                    if stdin
                        .write_all(text.as_bytes())
                        .and_then(|()| stdin.flush())
                        .is_err()
                    {
                        // Dropping `commands` makes the next send fail: the solver is gone.
                        return;
                    }
                }
            })
            .and_then(|_| {
                std::thread::Builder::new()
                    .name("alang-smt-reader".into())
                    .spawn(move || read_output(stdout, tx))
            });
        let mut proc = Proc {
            child,
            input,
            out,
            budget_ms,
        };
        if let Err(e) = threads {
            proc.kill();
            return Err(format!("cannot start a solver thread: {e}"));
        }
        let reply = proc.exec(
            "(set-option :print-success false)\n(get-info :name)\n(get-info :version)",
            deadline(START_TIMEOUT),
            None,
        );
        let label = match reply {
            Ok(got) => label_of(&got),
            Err(Fail::Timeout) => Err("it did not answer".into()),
            Err(Fail::Cancelled) => Err("it was cancelled".into()),
            Err(Fail::Died) => Err("it exited".into()),
            Err(Fail::Error(m)) => Err(m),
        };
        match label {
            Ok(label) => Ok((proc, label)),
            Err(why) => {
                proc.kill();
                Err(format!("cannot start {}: {why}", spec.path.display()))
            }
        }
    }

    /// Sends `cmds` and a sync marker, and collects every response before the marker. With
    /// `stop`, the wait polls it every [`POLL`] and gives up once it says so.
    fn exec(
        &mut self,
        cmds: &str,
        deadline: Option<Instant>,
        stop: Option<&Stop>,
    ) -> Result<Vec<Sexp>, Fail> {
        if self
            .input
            .send(format!("{cmds}\n(echo \"@sync\")\n"))
            .is_err()
        {
            return Err(Fail::Died);
        }
        let mut got = Vec::new();
        let mut error = None;
        loop {
            if stop.is_some_and(|s| s()) {
                return Err(Fail::Cancelled);
            }
            let left = deadline.map(|d| d.saturating_duration_since(Instant::now()));
            let e = match (left, stop) {
                (Some(left), None) => self.out.recv_timeout(left),
                (None, None) => self.out.recv().map_err(|_| RecvTimeoutError::Disconnected),
                // A slice of the wait, then the stop is polled again.
                (left, Some(_)) => {
                    match self.out.recv_timeout(left.map_or(POLL, |l| l.min(POLL))) {
                        Err(RecvTimeoutError::Timeout) if left.is_none_or(|l| l > POLL) => continue,
                        e => e,
                    }
                }
            };
            let e = match e {
                Ok(e) => e,
                Err(RecvTimeoutError::Timeout) => return Err(Fail::Timeout),
                Err(RecvTimeoutError::Disconnected) => {
                    return Err(error.map_or(Fail::Died, Fail::Error));
                }
            };
            match &e {
                Sexp::Atom(a) | Sexp::Str(a) if a == "@sync" => break,
                Sexp::Atom(a) if a == "success" => {}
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

/// The reader thread: sends each complete expression on stdout, and hangs up at EOF.
fn read_output(stdout: std::process::ChildStdout, tx: Sender<Sexp>) {
    let mut stdout = BufReader::new(stdout);
    let mut reader = Reader::default();
    let mut line = Vec::new();
    loop {
        line.clear();
        let eof = !matches!(stdout.read_until(b'\n', &mut line), Ok(n) if n > 0);
        let mut fed = reader.feed(&String::from_utf8_lossy(&line));
        if eof && fed.is_ok() {
            // Terminate a trailing atom so it is read.
            fed = reader.feed("\n");
        }
        while let Some(e) = reader.next_sexp() {
            if tx.send(e).is_err() {
                return;
            }
        }
        if let Err(m) = fed {
            let error = Sexp::List(vec![
                Sexp::Atom("error".into()),
                Sexp::Str(format!("unparseable output: {m}")),
            ]);
            if tx.send(error).is_err() {
                return;
            }
        }
        if eof {
            return;
        }
    }
}

/// How long the start-up handshake may take.
const START_TIMEOUT: Duration = Duration::from_secs(10);
/// The watchdog's slack beyond the solver's own timeout (A11).
const GRACE: Duration = Duration::from_millis(500);
/// How long follow-up commands (`get-info`, `reset`) may take, and the least `get-value` gets.
const FOLLOW_UP: Duration = Duration::from_secs(2);
/// cvc5's per-check limit before any query has set one.
const DEFAULT_BUDGET_MS: u64 = 2000;

/// A long-lived solver process; it restarts itself after a kill, crash or error.
pub struct Solver {
    spec: SolverSpec,
    label: String,
    proc: Option<Proc>,
    /// Processes started so far (1 after `start`).
    starts: u32,
    /// The caller's stop, polled while a query waits.
    cancel: Option<Stop>,
}

impl Solver {
    /// Spawns the solver and reads its name and version (A11). Err(why) when it can't start.
    pub fn start(spec: &SolverSpec) -> Result<Solver, String> {
        let (proc, label) = Proc::spawn(spec, DEFAULT_BUDGET_MS)?;
        Ok(Solver {
            spec: spec.clone(),
            label,
            proc: Some(proc),
            starts: 1,
            cancel: None,
        })
    }

    /// How many processes this solver has started (1 after [`Solver::start`]); a restart
    /// after a kill, crash or error adds one.
    #[doc(hidden)]
    pub fn starts(&self) -> u32 {
        self.starts
    }

    /// Which solver this is.
    pub fn flavour(&self) -> Flavour {
        self.spec.flavour
    }

    /// `z3 5.4.1`.
    pub fn label(&self) -> &str {
        &self.label
    }

    /// Makes every later query poll `stop` while it waits (see [`Stop`]); `None` removes it.
    pub fn set_stop(&mut self, stop: Option<Stop>) {
        self.cancel = stop;
    }

    /// Runs `q` within `timeout`, restarting the process first if a previous query killed it.
    /// Under a [`Stop`] that says so, it answers [`Answer::Cancelled`] without starting anything.
    pub fn query(&mut self, q: &Query, timeout: Duration) -> Reply {
        let answer = |answer| Reply {
            answer,
            values: None,
        };
        if self.cancel.as_ref().is_some_and(|s| s()) {
            return answer(Answer::Cancelled);
        }
        let ms = u64::try_from(timeout.as_millis())
            .unwrap_or(u64::MAX)
            .max(1);
        // cvc5 takes its limit on the command line, so a different budget needs a new process.
        if self.spec.flavour == Flavour::Cvc5
            && self.proc.as_ref().is_some_and(|p| p.budget_ms != ms)
        {
            self.stop();
        }
        if self.proc.is_none() {
            // A restart's handshake comes on top of `timeout`, and can take up to START_TIMEOUT.
            match Proc::spawn(&self.spec, ms) {
                Ok((p, _)) => {
                    self.proc = Some(p);
                    self.starts += 1;
                }
                Err(why) => return answer(Answer::Unknown(format!("internal: {why}"))),
            }
        }
        let timeout_opt = match self.spec.flavour {
            Flavour::Z3 => format!("(set-option :timeout {ms})\n"),
            Flavour::Cvc5 => String::new(),
        };
        let cmds = format!("(push 1)\n{}\n{timeout_opt}(check-sat)", q.script);
        let end = deadline(timeout.saturating_add(GRACE));
        let sent = Instant::now();
        let got = match self.run_or_fail(&cmds, end) {
            Ok(got) => got,
            // A11: a death once the solver's own timeout has come is that timeout (see
            // `unknown_reason`); a death before it stays an internal unknown.
            Err(Fail::Died) if sent.elapsed() >= timeout => return answer(Answer::Timeout),
            Err(fail) => return answer(answer_of(fail)),
        };
        let reply = match got.as_slice() {
            [Sexp::Atom(a)] if a == "sat" => {
                if q.values.is_empty() {
                    answer(Answer::Sat)
                } else {
                    match self.values(&q.values, end) {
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
                // The verdict is in; a failure to explain it is not a timeout.
                match self.run("(get-info :reason-unknown)", deadline(FOLLOW_UP)) {
                    Ok(got) => answer(unknown_reason(&got)),
                    Err(_) => return answer(Answer::Unknown("no reason given".into())),
                }
            }
            _ => return answer(self.bad("check-sat", &got)),
        };
        if reply.answer == Answer::Timeout {
            // z3 5.4.1 can crash on the command after a cancelled check-sat that involved
            // recursive functions (a segfault once the next query arrives), so a cancelled
            // process is replaced rather than reused. Queries are self-contained (A11).
            self.stop();
            return reply;
        }
        // `(reset)`, not `(pop 1)`: z3 5.4.1 also segfaults on the next check-sat after a `sat`
        // whose search unfolded recursive functions once that scope is popped; a reset avoids
        // it. It clears options too, so the A11 setup is sent again. A failed reset kills the
        // process (the next query restarts it) but keeps the verdict.
        let _ = self.run(
            "(reset)\n(set-option :print-success false)",
            deadline(FOLLOW_UP),
        );
        reply
    }

    /// Runs commands on the live process; any failure kills it and becomes an answer.
    fn run(&mut self, cmds: &str, deadline: Option<Instant>) -> Result<Vec<Sexp>, Answer> {
        self.run_or_fail(cmds, deadline).map_err(answer_of)
    }

    /// [`Solver::run`], with the failure itself.
    fn run_or_fail(&mut self, cmds: &str, deadline: Option<Instant>) -> Result<Vec<Sexp>, Fail> {
        let proc = self.proc.as_mut().expect("a running solver");
        let got = proc.exec(cmds, deadline, self.cancel.as_ref());
        if got.is_err() {
            self.stop();
        }
        got
    }

    /// The values of `terms` in the current model. A big model takes a while to print, so
    /// this may use what is left of the query's deadline, and at least [`FOLLOW_UP`].
    fn values(&mut self, terms: &[String], end: Option<Instant>) -> Result<Vec<Sexp>, Answer> {
        let got = self.run(
            &format!("(get-value ({}))", terms.join(" ")),
            end.zip(deadline(FOLLOW_UP)).map(|(a, b)| a.max(b)),
        )?;
        let shaped = matches!(got.as_slice(), [Sexp::List(pairs)]
            if pairs.len() == terms.len()
                && pairs.iter().all(|p| matches!(p, Sexp::List(tv) if tv.len() == 2)));
        if !shaped {
            return Err(self.bad("get-value", &got));
        }
        let Some(Sexp::List(pairs)) = got.into_iter().next() else {
            unreachable!("checked above")
        };
        Ok(pairs
            .into_iter()
            .filter_map(|p| match p {
                Sexp::List(tv) => tv.into_iter().nth(1),
                _ => None,
            })
            .collect())
    }

    /// Kills the process, if any; the next query starts a new one.
    fn stop(&mut self) {
        if let Some(p) = self.proc.take() {
            p.kill();
        }
    }

    /// An unexpected response leaves the process in an unknown state, so it is replaced.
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

/// An atom's or string's text, or any other expression as SMT text.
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

/// The answer a failed batch gives (A11): the watchdog's expiry is a timeout, and a death (EOF)
/// is an internal unknown, except as [`Solver::query`] makes it a timeout (see
/// [`unknown_reason`]).
fn answer_of(fail: Fail) -> Answer {
    match fail {
        Fail::Timeout => Answer::Timeout,
        Fail::Cancelled => Answer::Cancelled,
        Fail::Died => Answer::Unknown("internal: the solver died".into()),
        Fail::Error(m) => Answer::Unknown(format!("internal: {m}")),
    }
}

/// A11: a reason mentioning a timeout, cancellation or resource limit is a timeout. So is a
/// death while waiting for `check-sat`'s answer once the query's own timeout has passed: z3
/// 5.4.1 sometimes crashes (`ASSERTION VIOLATION` in theory_bv.cpp) when its `:timeout`
/// cancels a check-sat under load, and that crash is the timeout it was cancelling for. A
/// death before that point says nothing about the query: it stays `internal: the solver died`.
fn unknown_reason(got: &[Sexp]) -> Answer {
    let reason = info(got, ":reason-unknown")
        .map(text)
        .unwrap_or_else(|| "no reason given".into());
    let lower = reason.to_lowercase();
    if ["timeout", "canceled", "resource"]
        .iter()
        .any(|w| lower.contains(w))
    {
        Answer::Timeout
    } else {
        Answer::Unknown(reason)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sexp;

    #[test]
    fn detects_the_flavour_from_version_text() {
        assert_eq!(flavour_of("This is cvc5 version 1.2.0"), Ok(Flavour::Cvc5));
        assert_eq!(flavour_of("Z3 version 5.4.1 - 64 bit"), Ok(Flavour::Z3));
        assert!(flavour_of("foo").is_err());
    }

    /// An executable shell script `name` in a fresh scratch directory, for `probe`; `done`
    /// removes the directory.
    #[cfg(unix)]
    fn script(name: &str, body: &str) -> PathBuf {
        use std::os::unix::fs::PermissionsExt;
        let dir =
            std::env::temp_dir().join(format!("alang-smt-probe-{}-{name}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join(name);
        std::fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        path
    }

    #[cfg(unix)]
    fn done(script: &Path) {
        let _ = std::fs::remove_dir_all(script.parent().unwrap());
    }

    #[cfg(unix)]
    #[test]
    fn a_failing_version_probe_reports_its_stderr() {
        let p = script(
            "broken",
            "echo 'mise ERROR no version is set for z3' >&2\nexit 1",
        );
        let e = probe(&p, "ALANG_SMT", Duration::from_secs(10)).unwrap_err();
        assert!(e.contains("no version is set for z3"), "{e}");
        assert!(e.contains("from ALANG_SMT"), "{e}");
        assert!(!e.contains("not a supported solver"), "{e}");
        done(&p);
    }

    #[cfg(unix)]
    #[test]
    fn a_hanging_version_probe_times_out() {
        let p = script("hangs", "sleep 30");
        let started = Instant::now();
        let e = probe(&p, "ALANG_SMT", Duration::from_millis(300)).unwrap_err();
        assert!(e.contains("did not answer"), "{e}");
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "{:?}",
            started.elapsed()
        );
        done(&p);
    }

    /// A shim that exits but leaves a process holding its output open does not hang the probe.
    #[cfg(unix)]
    #[test]
    fn a_lingering_grandchild_does_not_hang_the_probe() {
        let p = script("lingers", "sleep 30 &\necho 'Z3 version 5.4.1'");
        let started = Instant::now();
        let _ = probe(&p, "ALANG_SMT", Duration::from_millis(500));
        assert!(
            started.elapsed() < Duration::from_secs(10),
            "{:?}",
            started.elapsed()
        );
        done(&p);
    }

    #[cfg(unix)]
    #[test]
    fn a_working_version_probe_gives_the_flavour() {
        let p = script("fake-z3", "echo 'Z3 version 5.4.1 - 64 bit'");
        assert_eq!(
            probe(&p, "ALANG_SMT", Duration::from_secs(10)),
            Ok(Flavour::Z3)
        );
        done(&p);
        let p = script("chatty", "echo hello\necho 'some warning' >&2");
        let e = probe(&p, "ALANG_SMT", Duration::from_secs(10)).unwrap_err();
        assert!(
            e.contains("not a supported solver") && e.contains("some warning"),
            "{e}"
        );
        done(&p);
    }

    #[test]
    fn the_setting_named_is_where_the_value_came_from() {
        assert_eq!(origin(Some("z3"), Some("/x")), "the solver override");
        assert_eq!(origin(None, Some("/x/z3")), "ALANG_SMT");
        assert_eq!(origin(None, Some("  ")), DEFAULT_ORIGIN);
        assert_eq!(origin(None, None), DEFAULT_ORIGIN);
        assert!(!DEFAULT_ORIGIN.starts_with("ALANG_SMT"));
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
            reason("(:reason-unknown \"Resource out\")"),
            Answer::Timeout
        );
        assert_eq!(
            reason("(:reason-unknown \"(incomplete quantifiers)\")"),
            Answer::Unknown("(incomplete quantifiers)".into())
        );
    }

    #[test]
    fn resolve_names_the_setting() {
        let e = SolverSpec::resolve(Some("/nonexistent/z3")).unwrap_err();
        assert!(
            e.starts_with("the solver override names /nonexistent/z3"),
            "{e}"
        );
        let e = SolverSpec::resolve(Some("relative/z3")).unwrap_err();
        assert!(e.contains("not z3, cvc5, none or an absolute path"), "{e}");
    }
}
