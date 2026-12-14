//! Evaluating an expression against a codebase: parse → check → convert → lower → run.

use std::time::Instant;

use alang_lower::Program;
use alang_store::{Codebase, HDef};
use alang_syntax::{AstPath, Diagnostic, parse_eval};
use alang_types::type_text;

use crate::budget::{Budget, Config, Fault};
use crate::expand::{Expansions, Phase, prepare};
use crate::locate::locate;
use crate::machine::{CapturedIo, Io, Shown, run_shown_noted};

#[derive(Debug, Clone, PartialEq)]
pub enum EvalOutcome {
    /// The value, printed canonically.
    Value(String),
    /// The program called `exit`.
    Exited(i64),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Evaluated {
    pub outcome: EvalOutcome,
    pub type_text: String,
    pub stdout: String,
    /// What the program wrote with `eprint`, when its output is captured.
    pub stderr: String,
    /// Notes on the run: its first network refusal (`net.not_allowed`, N4 plan A20), then its
    /// first file refusal (`fs.not_allowed`, F1).
    pub notes: Vec<Diagnostic>,
}

pub fn eval(cb: &Codebase, src: &str, config: &Config) -> Result<Evaluated, Vec<Diagnostic>> {
    eval_with(cb, src, config, &mut Expansions::default(), None)
}

/// `eval` with a caller-provided expansion cache. `io: None` captures the program's output into
/// `Evaluated.stdout`, up to `config.max_stdout` bytes. `Some(io)` sends it to `io` instead;
/// `Evaluated.stdout` is then empty. Splices can't print (`splice.io`), so all output is the
/// program's.
pub fn eval_with(
    cb: &Codebase,
    src: &str,
    config: &Config,
    cache: &mut Expansions,
    io: Option<&mut dyn Io>,
) -> Result<Evaluated, Vec<Diagnostic>> {
    prepare_eval(cb, src, config, cache)?
        .run(io)
        .map_err(|f| f.locate(cb))
}

/// An expression checked, expanded and lowered against a codebase: eval's snapshot (C5 plan,
/// A2). It never reads the codebase again, so it can run on any thread while the codebase
/// changes.
pub struct Prepared {
    pub prog: Program,
    pub type_text: String,
    config: Config,
    /// The one budget for everything: the splices drew from it, and the run continues it.
    budget: Budget,
    /// When preparing ended: time from then until `run` is queue time, not running time.
    ready: Instant,
    /// The entry, for locating a fault (`Failed::locate`).
    src: String,
    def: HDef,
}

const _: fn() = || {
    fn send<T: Send>() {}
    send::<Prepared>();
    send::<Failed>();
};

/// The first half of `eval_with`: parse, check, expand splices (with `cache`) and lower.
pub fn prepare_eval(
    cb: &Codebase,
    src: &str,
    config: &Config,
    cache: &mut Expansions,
) -> Result<Prepared, Vec<Diagnostic>> {
    let (directives, e) = parse_eval(src).map_err(|d| vec![d])?;
    let cx = cb.eval_context().map_err(|d| vec![d])?;
    let e = cx.resolve_expr(&directives, &e)?;
    // A program edge: leaving only std's Fs, it runs inside with-real-fs (V8 Q1 = A).
    let checked = cx.check_edge_expr(&e)?;
    let type_text = type_text(&checked.scheme.to_surface());
    let def = cx.convert(&checked).map_err(|d| vec![d])?;
    // One budget for everything: expanding splices, running the program and showing its value.
    let mut budget = Budget::new(config);
    let prog = prepare(
        cb,
        &cx,
        &def,
        Phase::Eval,
        config,
        &mut budget,
        &mut CapturedIo::with_limit(0),
        cache,
    )?;
    Ok(Prepared {
        prog,
        type_text,
        config: config.clone(),
        budget,
        ready: Instant::now(),
        src: src.to_string(),
        def,
    })
}

/// A prepared eval that did not finish with a value or an exit. A fault is located only by
/// `locate`, with a codebase: the run itself may have none. The run's notes follow the fault.
#[derive(Debug)]
pub struct Failed {
    failure: Failure,
    /// The run's notes (N4 plan A20, F1), after the fault's diagnostics.
    notes: Vec<Diagnostic>,
}

#[derive(Debug)]
enum Failure {
    /// Finished diagnostics, which need no codebase.
    Done(Vec<Diagnostic>),
    /// A fault, still to be located.
    Fault(Box<Faulted>),
}

/// A fault, the output written before it, and the entry it ran from.
#[derive(Debug)]
struct Faulted {
    fault: Fault,
    stdout: String,
    src: String,
    def: HDef,
}

impl Failed {
    /// The diagnostics, with a fault located (its path and backtrace) against `cb`, then the
    /// run's notes.
    pub fn locate(self, cb: &Codebase) -> Vec<Diagnostic> {
        let mut ds = match self.failure {
            Failure::Done(ds) => ds,
            Failure::Fault(f) => vec![fault_diagnostic(
                &f.fault,
                &f.stdout,
                locate(cb, Some((&f.src, &f.def)), &f.fault),
            )],
        };
        ds.extend(self.notes);
        ds
    }
}

impl Prepared {
    /// The converted entry expression: what it reaches, for the stale-code check (A1 T7).
    pub fn def(&self) -> &HDef {
        &self.def
    }

    /// The second half of `eval_with`: runs the program and shows its value. `io: None` captures
    /// the output into `Evaluated.stdout`; `Some(io)` sends it there. Time since preparing ended
    /// does not count against the timeout.
    pub fn run(self, io: Option<&mut dyn Io>) -> Result<Evaluated, Failed> {
        let Prepared {
            prog,
            type_text,
            config,
            mut budget,
            ready,
            src,
            def,
        } = self;
        budget.shift(ready.elapsed());
        let mut captured = CapturedIo::with_limit(config.max_stdout);
        let (r, heap, notes) = match io {
            Some(io) => run_shown_noted(&prog, io, &config, &mut budget, None),
            None => run_shown_noted(&prog, &mut captured, &config, &mut budget, None),
        };
        let mut io = captured;
        let stderr = io.take_stderr();
        let fault = |fault: Fault, stdout: &str| Failed {
            failure: Failure::Fault(Box::new(Faulted {
                fault,
                stdout: stdout.to_string(),
                src: src.clone(),
                def: def.clone(),
            })),
            notes: notes.clone(),
        };
        let outcome = match r {
            // Shown in the machine, before the globals were released (L1 A7).
            Ok(Shown::Value(s)) => {
                if config.check_leaks && heap.live() != 0 {
                    let d = Diagnostic::new(
                        "internal",
                        format!("{} objects are still alive after evaluation", heap.live()),
                    )
                    .hint("a reference-counting bug, or a cycle through a Ref or Array");
                    return Err(Failed {
                        failure: Failure::Done(vec![d]),
                        notes,
                    });
                }
                EvalOutcome::Value(s)
            }
            Ok(Shown::Exited(n)) => EvalOutcome::Exited(n),
            Err(f) => {
                if config.check_leaks && f.unwound && heap.live() != 0 {
                    let d = Diagnostic::new(
                        "internal",
                        format!(
                            "{} objects are still alive after a fault unwound",
                            heap.live()
                        ),
                    )
                    .hint(
                        "a reference-counting bug in unwinding, or a cycle through a Ref or Array",
                    );
                    return Err(Failed {
                        failure: Failure::Done(vec![d]),
                        notes,
                    });
                }
                return Err(fault(f, &io.stdout));
            }
        };
        Ok(Evaluated {
            outcome,
            type_text,
            stdout: io.into_text(),
            stderr,
            notes,
        })
    }
}

/// At most this many bytes of output go in a fault's hint: the last ones.
const HINT_OUTPUT: usize = 2000;

/// `f` as a diagnostic: at the innermost located node (or the blamed definition's root), with
/// `located`'s backtrace and then the output written before the fault as its hint.
pub(crate) fn fault_diagnostic(
    f: &Fault,
    stdout: &str,
    located: (Option<AstPath>, Option<String>),
) -> Diagnostic {
    let def = if f.def.is_empty() { "expr" } else { &f.def };
    let message = match f.origin {
        Some((h, _)) => format!("{} (in `{def}`, #{})", f.message, h.short()),
        None => f.message.clone(),
    };
    let message = match &f.task {
        Some(site) => format!("{message} (in a task spawned in `{site}`)"),
        None => message,
    };
    let (path, backtrace) = located;
    let d = Diagnostic::new(f.code, message).at_path(&path.unwrap_or_else(|| AstPath::root(def)));
    let output = (!stdout.is_empty()).then(|| {
        let mut start = stdout.len().saturating_sub(HINT_OUTPUT);
        while !stdout.is_char_boundary(start) {
            start += 1;
        }
        let ellipsis = if start > 0 { "…" } else { "" };
        format!("output before the fault:\n{ellipsis}{}", &stdout[start..])
    });
    match (backtrace, output) {
        (Some(b), Some(o)) => d.hint(format!("{b}\n\n{o}")),
        (Some(h), None) | (None, Some(h)) => d.hint(h),
        (None, None) => d,
    }
}
