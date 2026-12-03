//! What a front end types and lowers for a session: breakpoint conditions (D2a B4) and watch
//! targets (B6). Shared by the MCP server and the tests.

use std::sync::Arc;

use alang_lower::Program;
use alang_store::{Codebase, EvalContext, Held, NodeId, ProbeAt};
use alang_syntax::Diagnostic;

use super::{Condition, TypeRequest, WatchTarget};
use crate::budget::{Budget, Config};
use crate::expand::{Expansions, prepare_extension};
use crate::machine::CapturedIo;

/// Types `req.when` at its breakpoint's node (B4) and lowers it as an extension of `req.prog`:
/// for every instance of the definition when it checks so, else at the request's shapes (the
/// paused instance, D1.5; that typing's errors are the ones returned). A type other than the
/// built-in `Bool` is `debug.condition_type`: no user type prints as `Bool` (a type named
/// like a built-in, or ending in one in a namespace, is refused, and an old version prints as
/// `Name#hash`).
pub fn compile_condition(
    cb: &Codebase,
    cx: &EvalContext,
    req: &TypeRequest,
    config: &Config,
    cache: &mut Expansions,
) -> Result<Condition, Vec<Diagnostic>> {
    let at = ProbeAt::Member(req.member.0, req.member.1);
    let (probe, every_instance) = match cb.debug_probe(cx, at, req.node, &req.when) {
        Ok(p) => (p, true),
        Err(_) => {
            let held = cx.name_shapes(req.shapes.clone());
            (
                cb.debug_probe_held(cx, at, req.node, &req.when, &held)?,
                false,
            )
        }
    };
    if probe.type_text != "Bool" {
        return Err(vec![
            Diagnostic::new(
                "debug.condition_type",
                format!(
                    "a breakpoint's `when` must be a Bool; `{}` is {}",
                    req.when, probe.type_text
                ),
            )
            .hint("compare it to something, e.g. `(eq x 3)`"),
        ]);
    }
    let ext = prepare_extension(
        cb,
        cx,
        &req.prog,
        &probe.def,
        config,
        &mut Budget::new(config),
        &mut CapturedIo::with_limit(0),
        cache,
    )?;
    Ok(Condition {
        ext: Arc::new(ext),
        scope: probe.scope,
        every_instance,
    })
}

/// Types `expr` in a paused frame as `debug_eval` does (`debug_probe_held` at `at`, `node`,
/// with the frame's locals `held`) and lowers it as an extension of `prog`, for
/// `Session::watch` (B6). Its type must be a Ref or an Array (`debug.watch_type`); `index`
/// (an element watch) needs an Array.
#[allow(clippy::too_many_arguments)]
pub fn compile_watch(
    cb: &Codebase,
    cx: &EvalContext,
    at: ProbeAt,
    node: NodeId,
    expr: &str,
    held: &Held,
    index: Option<usize>,
    prog: &Program,
    config: &Config,
    cache: &mut Expansions,
) -> Result<WatchTarget, Vec<Diagnostic>> {
    let probe = cb.debug_probe_held(cx, at, node, expr, held)?;
    let t = &probe.type_text;
    let wrong = if t.starts_with("(Ref ") {
        index.map(|_| format!("`{expr}` is {t}: only an Array has elements to watch"))
    } else if t.starts_with("(Array ") {
        None
    } else {
        Some(format!("`{expr}` is {t}, not a Ref or an Array"))
    };
    if let Some(why) = wrong {
        return Err(vec![Diagnostic::new("debug.watch_type", why).hint(
            "locals can't be rebound: watch a Ref or Array, or an Array element with `index`",
        )]);
    }
    let ext = prepare_extension(
        cb,
        cx,
        prog,
        &probe.def,
        config,
        &mut Budget::new(config),
        &mut CapturedIo::with_limit(0),
        cache,
    )?;
    Ok(WatchTarget {
        ext: Arc::new(ext),
        scope: probe.scope,
        index,
    })
}
