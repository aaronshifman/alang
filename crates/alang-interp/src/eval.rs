//! Evaluating an expression against a codebase: parse → check → convert → lower → run.

use alang_lower::{LowerError, lower};
use alang_store::Codebase;
use alang_syntax::{AstPath, Diagnostic, parse_expr};
use alang_types::{check_expr, type_text};

use crate::budget::{Budget, Config, Fault};
use crate::machine::{CapturedIo, Outcome, run};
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
}

pub fn eval(cb: &Codebase, src: &str, config: &Config) -> Result<Evaluated, Vec<Diagnostic>> {
    let e = parse_expr(src).map_err(|d| vec![d])?;
    let cx = cb.eval_context().map_err(|d| vec![d])?;
    let checked = check_expr(cx.env(), &e)?;
    let type_text = type_text(&checked.scheme.to_surface());
    let def = cx.convert(&checked).map_err(|d| vec![d])?;
    let prog = lower(cb, &def).map_err(|e| vec![lower_diagnostic(e)])?;
    prog.validate()
        .map_err(|m| vec![Diagnostic::new("internal", format!("invalid Low IR: {m}"))])?;
    let mut io = CapturedIo::default();
    let (r, mut heap) = run(&prog, &mut io, config);
    let outcome = match r {
        Ok(Outcome::Value(w)) => {
            let s = show(&heap, &prog.ctors, w, &mut Budget::new(config))
                .map_err(|f| vec![fault_diagnostic(&f, &io.stdout)])?;
            heap.dec(w)
                .map_err(|f| vec![fault_diagnostic(&f, &io.stdout)])?;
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
        Err(f) => return Err(vec![fault_diagnostic(&f, &io.stdout)]),
    };
    Ok(Evaluated {
        outcome,
        type_text,
        stdout: io.stdout,
    })
}

fn lower_diagnostic(e: LowerError) -> Diagnostic {
    match e {
        LowerError::Unsupported { what, def } => Diagnostic::new(
            "eval.unsupported",
            format!("`{what}` cannot be evaluated in the image yet (in `{def}`)"),
        )
        .at_path(&AstPath::root(def))
        .hint("staged code runs at build time"),
        LowerError::QuoteAtRuntime { def } => Diagnostic::new(
            "build.quote_at_runtime",
            format!("`{def}` builds quoted code at runtime; quotes may only run inside a splice"),
        )
        .at_path(&AstPath::root(def)),
        LowerError::Source(d) => d,
        LowerError::Internal(m) => Diagnostic::new("internal", m),
    }
}

/// At most this many bytes of output go in a fault's hint: the last ones.
const HINT_OUTPUT: usize = 2000;

fn fault_diagnostic(f: &Fault, stdout: &str) -> Diagnostic {
    let def = if f.def.is_empty() { "expr" } else { &f.def };
    let message = match f.origin {
        Some((h, _)) => format!("{} (in `{def}`, #{})", f.message, h.short()),
        None => f.message.clone(),
    };
    let d = Diagnostic::new(f.code, message).at_path(&AstPath::root(def));
    if stdout.is_empty() {
        return d;
    }
    let mut start = stdout.len().saturating_sub(HINT_OUTPUT);
    while !stdout.is_char_boundary(start) {
        start += 1;
    }
    let ellipsis = if start > 0 { "…" } else { "" };
    d.hint(format!(
        "output before the fault:\n{ellipsis}{}",
        &stdout[start..]
    ))
}
