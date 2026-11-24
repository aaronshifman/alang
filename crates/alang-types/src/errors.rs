//! Diagnostics shared by inference and program checking.

use alang_syntax::{AstPath, Diagnostic};

use crate::env::OPAQUE_TYPES;
use crate::print::{Namer, type_text};
use crate::suggest::suggest;
use crate::ty::{Tvs, Ty};
use crate::unify::UnifyError;

/// Turns a failed `unify(expected, actual)` into a diagnostic at `path`.
pub(crate) fn unify_error(
    tvs: &Tvs,
    expected: &Ty,
    actual: &Ty,
    err: UnifyError,
    path: &AstPath,
) -> Diagnostic {
    match err {
        UnifyError::Mismatch(x, y) => {
            let (e, a) = tvs.show_pair(expected, actual);
            let (xs, ys) = tvs.show_pair(&x, &y);
            let msg = if xs == e && ys == a {
                format!("expected {e}, found {a}")
            } else {
                format!("expected {e}, found {a} ({xs} is not {ys})")
            };
            Diagnostic::new("type.mismatch", msg)
                .at_path(path)
                .expected(e)
                .actual(a)
        }
        UnifyError::Occurs(..) | UnifyError::SkolemOccurs(_) => {
            let (e, a) = tvs.show_pair(expected, actual);
            Diagnostic::new(
                "type.infinite_type",
                format!("{e} and {a} cannot be equal: that would be an infinite type"),
            )
            .at_path(path)
            .expected(e)
            .actual(a)
        }
        UnifyError::NotFirstOrder(t) => not_first_order(tvs, &t, path),
        UnifyError::NotSendable {
            origin,
            ty,
            culprit,
        } => not_sendable(tvs, &origin, &ty, &culprit, path),
        UnifyError::NeedsAnnotation => Diagnostic::new(
            "type.gadt_needs_annotation",
            "this match refines types through a GADT constructor, so the types involved must be \
             known from an annotation",
        )
        .at_path(path)
        .hint(
            "annotate the enclosing definition, e.g. (def f : (forall (t) (-> (Expr t) t)) ...), \
             or the match itself, with (the TYPE (match ...))",
        ),
        UnifyError::EffectMismatch(x, y) => {
            let (e, a) = tvs.show_pair(expected, actual);
            let mut namer = Namer::new();
            let (xs, ys) = (tvs.row_text(&x, &mut namer), tvs.row_text(&y, &mut namer));
            Diagnostic::new(
                "type.effect_mismatch",
                format!("expected effects {xs}, found {ys}"),
            )
            .at_path(path)
            .expected(e)
            .actual(a)
        }
        UnifyError::Escape(s) => {
            let ts = type_text(&tvs.to_surface(&s, &mut Namer::new()));
            Diagnostic::new(
                "type.skolem_escape",
                format!("the existential type {ts}, unpacked by a constructor pattern, would escape its match arm"),
            )
            .at_path(path)
            .actual(ts)
            .hint("an existential type can only be used inside the arm that unpacks it")
        }
    }
}

/// A call (or reference) whose effects the context does not allow.
pub(crate) fn effect_error(
    tvs: &Tvs,
    ctx: &Ty,
    row: &Ty,
    err: UnifyError,
    path: &AstPath,
) -> Diagnostic {
    let UnifyError::EffectMismatch(..) = err else {
        return unify_error(tvs, ctx, row, err, path);
    };
    let mut n = Namer::new();
    let allowed = tvs.row_text(ctx, &mut n);
    let found = tvs.row_text(row, &mut n);
    Diagnostic::new(
        "type.effect_mismatch",
        format!("this has effects {found}, but only {allowed} is allowed here"),
    )
    .at_path(path)
    .expected(allowed)
    .actual(found)
    .hint(
        "add the effects to the enclosing annotation's row, e.g. (! [io] T), or write its arrow \
         without ! so they are inferred",
    )
}

pub(crate) fn not_first_order(tvs: &Tvs, t: &Ty, path: &AstPath) -> Diagnostic {
    let ts = type_text(&tvs.to_surface(t, &mut Namer::new()));
    // A skolem is only ever a violation when it was introduced by a pattern: a constructor's
    // type variable, which the value's creator chose.
    if let Ty::Con(n, _) = t
        && OPAQUE_TYPES.contains(&n.as_str())
    {
        return Diagnostic::new(
            "type.not_first_order",
            format!(
                "`{n}` values have identity but no structure, so eq, compare, hash and show \
                 cannot be used on them"
            ),
        )
        .at_path(path)
        .actual(ts);
    }
    let msg = if matches!(t, Ty::Skolem(..)) {
        format!(
            "`{ts}` is a type chosen where this value was constructed, so it may contain \
             functions, but a first-order type is required here"
        )
    } else {
        format!("{ts} contains a function, but a first-order type is required here")
    };
    Diagnostic::new("type.not_first_order", msg)
        .at_path(path)
        .actual(ts)
        .hint("eq, compare, hash and show only work on types without functions")
}

pub(crate) fn not_sendable(
    tvs: &Tvs,
    origin: &str,
    t: &Ty,
    culprit: &str,
    path: &AstPath,
) -> Diagnostic {
    let ts = type_text(&tvs.to_surface(t, &mut Namer::new()));
    let why = if ts == culprit && culprit != "Ref" && culprit != "Array" {
        return Diagnostic::new(
            "type.not_sendable",
            format!(
                "{}`{culprit}` holds a Ref or Array, so it cannot cross a task boundary",
                if origin.is_empty() {
                    String::new()
                } else {
                    format!("`{origin}`: ")
                }
            ),
        )
        .at_path(path)
        .actual(ts)
        .hint(
            "values passed to spawn, send, mutex, with-mutex, timeout or race (and what their \
             thunks return) must not contain Ref or Array; pass immutable data, or keep shared \
             state in a Mutex",
        );
    } else if culprit == "Ref" || culprit == "Array" {
        format!("contains `{culprit}`")
    } else {
        format!("contains `{culprit}`, a data type that holds a Ref or Array")
    };
    let lead = if origin.is_empty() {
        String::new()
    } else {
        format!("`{origin}`: ")
    };
    Diagnostic::new(
        "type.not_sendable",
        format!("{lead}{ts} {why}, so it cannot cross a task boundary"),
    )
    .at_path(path)
    .actual(ts)
    .hint(
        "values passed to spawn, send, mutex, with-mutex, timeout or race (and what their \
         thunks return) must not contain Ref or Array; pass immutable data, or keep shared \
         state in a Mutex",
    )
}

pub(crate) fn unknown_name<'a>(
    code: &str,
    what: &str,
    name: &str,
    candidates: impl IntoIterator<Item = &'a str>,
    path: &AstPath,
) -> Diagnostic {
    let d = Diagnostic::new(code, format!("unknown {what} `{name}`")).at_path(path);
    match suggest(name, candidates) {
        Some(s) => d.hint(format!("did you mean `{s}`?")),
        None => d,
    }
}

pub(crate) fn duplicate_binding(name: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "resolve.duplicate_binding",
        format!("`{name}` is bound twice"),
    )
    .at_path(path)
}

pub(crate) fn ctor_arity(name: &str, expected: usize, actual: usize, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "type.ctor_arity",
        format!("`{name}` takes {expected} field(s), got {actual}"),
    )
    .at_path(path)
    .expected(expected.to_string())
    .actual(actual.to_string())
    .hint("constructors must be applied to all their fields; use (fn ...) for partial application")
}
