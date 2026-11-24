#![allow(clippy::result_large_err)]
//! The native backend: Low IR → LLVM IR → a binary (design: Plan 6 spec, "6a design").

mod driver;
mod emit;

use std::path::{Path, PathBuf};

use alang_interp::{Budget, CapturedIo, Config, Expansions, Phase, prepare};
use alang_lower::{Op, Stmt};
use alang_store::Codebase;
use alang_syntax::{AstPath, Diagnostic, Expr, Lit, Type};
use alang_types::{check_expr, type_text};

pub use driver::{RUNTIME_C, compile, compile_with, find_clang};
pub use emit::{FIRST_RESERVED_TAG, const_word, emit};

#[derive(Debug, Clone)]
pub struct Built {
    pub binary: PathBuf,
    pub ll: String,
}

/// Compiles the current definition `main : (-> Unit Unit)` to the executable `out`.
///
/// Splices run at build time under one default budget; what they print is discarded (the
/// binary's output is only what `main` prints when it runs).
pub fn build(cb: &Codebase, main: &str, out: &Path) -> Result<Built, Vec<Diagnostic>> {
    build_with(cb, main, out, &mut Expansions::default())
}

/// `build` with a caller-provided expansion cache: expansions already in `cache` are reused and
/// new ones are added to it.
pub fn build_with(
    cb: &Codebase,
    main: &str,
    out: &Path,
    cache: &mut Expansions,
) -> Result<Built, Vec<Diagnostic>> {
    let sanitize = driver::sanitize_from_env();
    build_inner(cb, main, out, cache, sanitize.as_deref())
}

/// `build` with the sanitizer `kind` (`thread` or `address`), whatever `ALANG_SANITIZE` says.
pub fn build_sanitized(
    cb: &Codebase,
    main: &str,
    out: &Path,
    kind: &str,
) -> Result<Built, Vec<Diagnostic>> {
    build_inner(cb, main, out, &mut Expansions::default(), Some(kind))
}

fn build_inner(
    cb: &Codebase,
    main: &str,
    out: &Path,
    cache: &mut Expansions,
    sanitize: Option<&str>,
) -> Result<Built, Vec<Diagnostic>> {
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
    let config = Config::default();
    let mut budget = Budget::new(&config);
    let mut splice_output = CapturedIo::default();
    let prog = prepare(
        cb,
        &cx,
        &def,
        Phase::Build,
        &config,
        &mut budget,
        &mut splice_output,
        cache,
    )?;
    let cancelling = prog
        .funs
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.stmts)
        .find_map(|s| match s {
            Stmt::Let(_, Op::Prim { prim, .. }) if prim.needs_cancellation() => Some(*prim),
            _ => None,
        });
    if let Some(p) = cancelling {
        return Err(vec![
            Diagnostic::new(
                "build.unsupported",
                format!(
                    "`{}` needs task cancellation, which native binaries support from C4 (run \
                     it with eval for now)",
                    p.name()
                ),
            )
            .at_path(&AstPath::root(main)),
        ]);
    }
    let ll = emit(&prog).map_err(|m| vec![Diagnostic::new("internal", m)])?;
    compile_with(&ll, out, sanitize).map_err(|d| vec![d])?;
    Ok(Built {
        binary: out.to_path_buf(),
        ll,
    })
}
