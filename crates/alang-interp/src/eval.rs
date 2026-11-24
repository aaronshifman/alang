//! Evaluating an expression against a codebase: parse → check → convert → lower → run.

use alang_store::Codebase;
use alang_syntax::{AstPath, Diagnostic, parse_eval};
use alang_types::{check_expr, type_text};

use crate::budget::{Budget, Config, Fault};
use crate::expand::{Expansions, Phase, prepare};
use crate::locate::locate;
use crate::machine::{CapturedIo, Io, Outcome, run};
use crate::structural::show;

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
}

pub fn eval(cb: &Codebase, src: &str, config: &Config) -> Result<Evaluated, Vec<Diagnostic>> {
    eval_with(cb, src, config, &mut Expansions::default(), None)
}

/// `eval` with a caller-provided expansion cache. `io: None` captures the program's output into
/// `Evaluated.stdout` (after any splice output), up to `config.max_stdout` bytes. `Some(io)`
/// sends the output to `io` instead: first what splices printed while expanding, then the
/// program's own; `Evaluated.stdout` is then empty.
pub fn eval_with(
    cb: &Codebase,
    src: &str,
    config: &Config,
    cache: &mut Expansions,
    io: Option<&mut dyn Io>,
) -> Result<Evaluated, Vec<Diagnostic>> {
    let (directives, e) = parse_eval(src).map_err(|d| vec![d])?;
    let cx = cb.eval_context().map_err(|d| vec![d])?;
    let e = cx.resolve_expr(&directives, &e)?;
    let checked = check_expr(cx.env(), &e)?;
    let type_text = type_text(&checked.scheme.to_surface());
    let def = cx.convert(&checked).map_err(|d| vec![d])?;
    // One budget for everything: expanding splices, running the program and showing its value.
    // Splice output comes first in `stdout`.
    let mut budget = Budget::new(config);
    let mut captured = CapturedIo::with_limit(config.max_stdout);
    let prog = prepare(
        cb,
        &cx,
        &def,
        Phase::Eval,
        config,
        &mut budget,
        &mut captured,
        cache,
    )?;
    let (r, mut heap) = match io {
        Some(io) => {
            // Splice output comes before the program's.
            let spliced = std::mem::replace(&mut captured, CapturedIo::with_limit(0));
            let text = spliced.into_text();
            if !text.is_empty() {
                io.print(&text);
            }
            run(&prog, io, config, &mut budget)
        }
        None => run(&prog, &mut captured, config, &mut budget),
    };
    let mut io = captured;
    let stderr = io.take_stderr();
    let outcome = match r {
        Ok(Outcome::Value(w)) => {
            let s = show(&heap, &prog, w, &mut budget).map_err(|f| {
                vec![fault_diagnostic(
                    &f,
                    &io.stdout,
                    locate(cb, Some((src, &def)), &f),
                )]
            })?;
            heap.dec(w).map_err(|f| {
                vec![fault_diagnostic(
                    &f,
                    &io.stdout,
                    locate(cb, Some((src, &def)), &f),
                )]
            })?;
            if config.check_leaks && heap.live() != 0 {
                return Err(vec![
                    Diagnostic::new(
                        "internal",
                        format!("{} objects are still alive after evaluation", heap.live()),
                    )
                    .hint("a reference-counting bug, or a cycle through a Ref or Array"),
                ]);
            }
            EvalOutcome::Value(s)
        }
        Ok(Outcome::Exited(n)) => EvalOutcome::Exited(n),
        Err(f) => {
            if config.check_leaks && f.unwound && heap.live() != 0 {
                return Err(vec![
                    Diagnostic::new(
                        "internal",
                        format!(
                            "{} objects are still alive after a fault unwound",
                            heap.live()
                        ),
                    )
                    .hint(
                        "a reference-counting bug in unwinding, or a cycle through a Ref or Array",
                    ),
                ]);
            }
            return Err(vec![fault_diagnostic(
                &f,
                &io.stdout,
                locate(cb, Some((src, &def)), &f),
            )]);
        }
    };
    Ok(Evaluated {
        outcome,
        type_text,
        stdout: io.into_text(),
        stderr,
    })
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
