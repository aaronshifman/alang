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
    let (r, heap) = run(&prog, &mut io, config);
    let outcome = match r {
        Ok(Outcome::Value(w)) => EvalOutcome::Value(
            show(&heap, &prog.ctors, w, &mut Budget::new(config))
                .map_err(|f| vec![fault_diagnostic(&f, &io.stdout)])?,
        ),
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
        LowerError::Source(d) => d,
        LowerError::Internal(m) => Diagnostic::new("internal", m),
    }
}

fn fault_diagnostic(f: &Fault, stdout: &str) -> Diagnostic {
    // `len/fn2` and `add/curry1` belong to `len` and `add`.
    let def = f
        .fun
        .split('/')
        .next()
        .filter(|s| !s.is_empty())
        .unwrap_or("expr");
    let message = match f.origin {
        Some((h, _)) => format!("{} (in `{def}`, #{})", f.message, h.short()),
        None => f.message.clone(),
    };
    let d = Diagnostic::new(f.code, message).at_path(&AstPath::root(def));
    if stdout.is_empty() {
        d
    } else {
        d.hint(format!("output before the fault:\n{stdout}"))
    }
}
