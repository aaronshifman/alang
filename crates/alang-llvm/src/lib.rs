#![allow(clippy::result_large_err)]
//! The native backend: Low IR → LLVM IR → a binary (design: Plan 6 spec, "6a design").

mod driver;
mod emit;

use std::path::{Path, PathBuf};

use alang_lower::{LowerError, lower};
use alang_store::Codebase;
use alang_syntax::{AstPath, Diagnostic, Expr, Lit, Type};
use alang_types::{check_expr, type_text};

pub use driver::{RUNTIME_C, compile, find_clang};
pub use emit::{FIRST_RESERVED_TAG, const_word, emit};

#[derive(Debug, Clone)]
pub struct Built {
    pub binary: PathBuf,
    pub ll: String,
}

/// Compiles the current definition `main : (-> Unit Unit)` to the executable `out`.
pub fn build(cb: &Codebase, main: &str, out: &Path) -> Result<Built, Vec<Diagnostic>> {
    let cx = cb.eval_context().map_err(|d| vec![d])?;
    let m = check_expr(cx.env(), &Expr::Var(main.to_string()))?;
    let ty = type_text(&m.scheme.to_surface());
    // `main` qualifies when (-> Unit Unit) is an instance of its type, e.g. `(fn () (exit 7))`.
    let unit = || Type::Con("Unit".to_string(), vec![]);
    let want = Type::Fun(vec![unit()], Box::new(unit()));
    if check_expr(
        cx.env(),
        &Expr::The(want, Box::new(Expr::Var(main.to_string()))),
    )
    .is_err()
    {
        return Err(vec![
            Diagnostic::new(
                "build.main_type",
                format!("`{main}` must have type (-> Unit Unit)"),
            )
            .at_path(&AstPath::root(main))
            .expected("(-> Unit Unit)")
            .actual(ty),
        ]);
    }
    let call = Expr::App(
        Box::new(Expr::Var(main.to_string())),
        vec![Expr::Lit(Lit::Unit)],
    );
    let checked = check_expr(cx.env(), &call)?;
    let def = cx.convert(&checked).map_err(|d| vec![d])?;
    let prog = lower(cb, &def).map_err(|e| {
        vec![match e {
            LowerError::Unsupported { what, def } => Diagnostic::new(
                "build.unsupported",
                format!("`{what}` is not supported by the native backend yet (in `{def}`)"),
            )
            .at_path(&AstPath::root(def)),
            LowerError::QuoteAtRuntime { def } => Diagnostic::new(
                "build.quote_at_runtime",
                format!(
                    "`{def}` builds quoted code at runtime; quotes may only run inside a splice"
                ),
            )
            .at_path(&AstPath::root(def)),
            LowerError::Source(d) => d,
            LowerError::Internal(m) => Diagnostic::new("internal", m),
        }]
    })?;
    prog.validate()
        .map_err(|m| vec![Diagnostic::new("internal", format!("invalid Low IR: {m}"))])?;
    let ll = emit(&prog).map_err(|m| vec![Diagnostic::new("internal", m)])?;
    compile(&ll, out).map_err(|d| vec![d])?;
    Ok(Built {
        binary: out.to_path_buf(),
        ll,
    })
}
