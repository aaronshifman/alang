#![allow(clippy::result_large_err)]
//! The native backend: Low IR → LLVM IR → a binary (design: Plan 6 spec, "6a design").

mod driver;
mod emit;

use std::path::{Path, PathBuf};

use alang_interp::{Budget, CapturedIo, Config, Expansions, Phase, prepare};
use alang_store::{Codebase, MemberRef, edge_wrap};
use alang_syntax::{AstPath, Diagnostic, Expr, Lit, Type};
use alang_types::{check_expr, type_text, user_spine_labels};

pub use driver::{RUNTIME_C, TLS_LIB, compile, compile_with, find_clang};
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
/// new ones are added to it. Refuses (`build.stale`) when `main` reaches code in todo (A1 T7).
pub fn build_with(
    cb: &Codebase,
    main: &str,
    out: &Path,
    cache: &mut Expansions,
) -> Result<Built, Vec<Diagnostic>> {
    refuse_stale(cb, main)?;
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

/// `build.stale`, one per name in todo that `main` reaches: a binary would bake in the version
/// from before the change (A1 T7, H-2). A builtin or prelude `main` is no stored name and reaches
/// nothing.
fn refuse_stale(cb: &Codebase, main: &str) -> Result<(), Vec<Diagnostic>> {
    let stale = match cb.stale_from_name(main) {
        Ok(s) => s,
        Err(d) if d.code == "store.not_found" => Vec::new(),
        Err(d) => return Err(vec![d]),
    };
    if stale.is_empty() {
        return Ok(());
    }
    Err(stale
        .iter()
        .map(|s| {
            Diagnostic::new(
                "build.stale",
                format!(
                    "`{main}` reaches `{}`, which is in todo ({})",
                    s.name, s.reason
                ),
            )
            .hint("fix it first: see `todo`, then `update` it")
        })
        .collect())
}

/// `build.has_holes` when `holed` (definitions as `name (?1, ?acc)`) is not empty.
fn has_holes(main: &str, holed: Vec<String>) -> Result<(), Vec<Diagnostic>> {
    if holed.is_empty() {
        return Ok(());
    }
    Err(vec![
        Diagnostic::new(
            "build.has_holes",
            format!(
                "`{main}` reaches definitions with holes: {}",
                holed.join(", ")
            ),
        )
        .at_path(&AstPath::root(main))
        .hint("fill them first (`todo` lists each hole with its type and candidates)"),
    ])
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
    // Holes would fault at run time; a binary refuses them up front (TH1). `main` resolved, so
    // it is a stored term, or a builtin or prelude function (holding none, as `holes_reachable`
    // says), which the type check below refuses.
    has_holes(main, cb.holes_reachable(main).map_err(|d| vec![d])?)?;
    let ty = type_text(&m.scheme.to_surface());
    // `main` qualifies when (-> Unit Unit) is an instance of its type, e.g. `(fn () (exit 7))`.
    let unit = || Type::Con("Unit".to_string(), vec![]);
    let want = Type::Fun(vec![unit()], Box::new(unit()));
    if check_expr(
        cx.env(),
        &Expr::The(Box::new(want), Box::new(Expr::Var(main.to_string()))),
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
    // Nothing outside `main` handles a user effect (H8), except std's Fs: a `main` leaving
    // only that runs inside std's with-real-fs (V8 Q1 = A).
    let user = user_spine_labels(&m.scheme);
    let handler = cx.edge_handler(&user);
    if !user.is_empty() && handler.is_none() {
        return Err(vec![
            Diagnostic::new(
                "type.unhandled_effect",
                format!(
                    "`{main}` performs {}, which no handler handles",
                    user.join(", ")
                ),
            )
            .at_path(&AstPath::root(main))
            .actual(ty)
            .hint(cx.edge_refusal_hint(
                &user,
                "wrap main's body in (handle …), with a clause for each operation",
            )),
        ]);
    }
    let mut call = Expr::App(
        Box::new(Expr::Var(main.to_string())),
        vec![Expr::Lit(Lit::Unit)],
    );
    if let Some(h) = handler {
        call = edge_wrap(&h, &call);
    }
    let checked = check_expr(cx.env(), &call)?;
    let def = cx.convert(&checked).map_err(|d| vec![d])?;
    let config = Config::default();
    let mut budget = Budget::new(&config);
    // `prepare` takes an io for the splices it runs, but they run without io (`splice.io`), so
    // nothing ever reaches it.
    let mut unused_io = CapturedIo::default();
    let prog = prepare(
        cb,
        &cx,
        &def,
        Phase::Build,
        &config,
        &mut budget,
        &mut unused_io,
        cache,
    )?;
    // A data type's via functions are no `deps`, so the check above misses one with holes.
    let lowered = prog
        .members
        .keys()
        .map(|&(hash, idx)| MemberRef { hash, idx });
    has_holes(main, cb.holes_among(lowered).map_err(|d| vec![d])?)?;
    let ll = emit(&prog).map_err(|m| vec![Diagnostic::new("internal", m)])?;
    compile_with(&ll, out, sanitize).map_err(|d| vec![d])?;
    Ok(Built {
        binary: out.to_path_buf(),
        ll,
    })
}
