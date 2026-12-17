//! Diagnostics shared by inference and program checking.

use alang_syntax::{AstPath, Diagnostic, Expr};

use crate::effects::{Labels, RowLabels};
use crate::env::OPAQUE_TYPES;
use crate::print::{Namer, type_text};
use crate::suggest::suggest;
use crate::ty::{Tvs, Ty, ULabel};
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
        UnifyError::EffectMismatch(x, y, in_constructor) => {
            let (e, a) = tvs.show_pair(expected, actual);
            let (xs, ys) = shown_rows(tvs, &x, &y);
            let d = Diagnostic::new(
                "type.effect_mismatch",
                format!("expected effects {xs}, found {ys}"),
            )
            .at_path(path)
            .expected(e)
            .actual(a);
            // A row inside a type constructor's argument is never opened, so it must be equal
            // whichever side has fewer effects (and either side may be the function passed).
            // Elsewhere, at an argument, a function named or written there has its row opened, so
            // the mismatch is a function passed with more effects than its parameter allows, or
            // one with fewer whose row was fixed elsewhere (e.g. read out of a Ref). A row deeper
            // than the argument's result spine (a parameter's own parameter) gets no hint.
            let at_arg = path
                .to_string()
                .rsplit('/')
                .next()
                .is_some_and(|s| s.starts_with("arg["));
            if builtin_only(tvs, &x, &y) || builtin_only(tvs, &y, &x) {
                d.hint(BUILTIN_ONLY)
            } else if in_constructor {
                d.hint(INVARIANT)
            } else if at_arg && has_more(tvs, &y, &x) {
                d.hint(format!(
                    "the function passed here may do {ys}, but the parameter's type allows only {xs}"
                ))
            } else if at_arg && on_spine(tvs, actual, &y) {
                d.hint(format!(
                    "this function's row was fixed where it was made or stored (e.g. read out of \
                     a Ref), so it must equal the parameter's {xs}; bind it to a name with let \
                     and pass the name, which is widened to fit a larger row"
                ))
            } else {
                d
            }
        }
        UnifyError::UserEffectInTask {
            origin,
            label,
            rigid,
        } => user_effect_in_task(&origin, &label, rigid, path),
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

const INVARIANT: &str = "a row inside a type constructor's argument (Ref, Array, Chan, a data \
                         type…; a function type's row there included) is kept exactly, so these rows must be equal; \
                         a function read out of a Ref or a data value is widened to fit only once \
                         bound to a name";

/// Whether `row` (zonked) is the row of an arrow on `t`'s result spine.
fn on_spine(tvs: &Tvs, t: &Ty, row: &Ty) -> bool {
    (0..)
        .map_while(|n| tvs.spine_row(t, n))
        .any(|r| tvs.zonk(&r) == *row)
}

/// Whether row `found` has a label (or a tail) that row `allowed` lacks.
fn has_more(tvs: &Tvs, found: &Ty, allowed: &Ty) -> bool {
    let (fl, fu, ft) = tvs.row_parts(found);
    let (al, au, at) = tvs.row_parts(allowed);
    !RowLabels::new(fl, fu)
        .minus(&RowLabels::new(al, au))
        .is_empty()
        || (ft.is_some() && ft != at)
}

const BUILTIN_ONLY: &str = "this arrow allows only built-in effects (as arrows written without ! \
                            in operation types and data fields do); handle the user effect inside \
                            the function, or, for a data field, add a row parameter: \
                            `(data (T e) … (! e …))`";

/// `allowed` is the closed row of every built-in effect (the row of an arrow written without `!`
/// inside an operation's type or a data field (U2), or one the user wrote), and `found` has a
/// user effect, which no such arrow allows.
fn builtin_only(tvs: &Tvs, allowed: &Ty, found: &Ty) -> bool {
    let (l, u, tail) = tvs.row_parts(allowed);
    l == Labels::ALL && u.is_empty() && tail.is_none() && !tvs.row_parts(found).1.is_empty()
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
        // Two labels of one effect whose arguments differ (one label per name, H2).
        if let UnifyError::Mismatch(x, y) = &err {
            let mut n = Namer::new();
            let (allowed, found) = shown_rows_in(tvs, ctx, row, &mut n);
            let (xs, ys) = tvs.show_pair_in(x, y, &mut n);
            return Diagnostic::new(
                "type.effect_mismatch",
                format!(
                    "this has effects {found}, but only {allowed} is allowed here: the same \
                     effect with different arguments ({xs} and {ys} differ)"
                ),
            )
            .at_path(path)
            .expected(allowed)
            .actual(found)
            .hint(ONE_LABEL_PER_NAME);
        }
        return unify_error(tvs, ctx, row, err, path);
    };
    let (allowed, found) = shown_rows(tvs, ctx, row);
    let extra = tvs.row_parts(row).0.minus(tvs.row_parts(ctx).0);
    let mut hint = "add the effects to the enclosing annotation's row, e.g. (! [io] T), or write \
                    its arrow without ! so they are inferred"
        .to_string();
    if builtin_only(tvs, ctx, row) {
        hint = BUILTIN_ONLY.to_string();
    } else if extra.contains(Labels::DIV) {
        hint.push_str(
            "; if a top-level definition terminates, `(assume-total NAME)` removes div; define \
             the claim before code that relies on it",
        );
    }
    Diagnostic::new(
        "type.effect_mismatch",
        format!("this has effects {found}, but only {allowed} is allowed here"),
    )
    .at_path(path)
    .expected(allowed)
    .actual(found)
    .hint(hint)
}

/// Two rows for a message, with a flexible row variable that occurs in only one of them left
/// out, as `to_surface` leaves out a row variable that occurs once (A17): `[div]`, not
/// `[div | e]`. Rigid (annotated) row variables are always shown.
fn shown_rows(tvs: &Tvs, a: &Ty, b: &Ty) -> (String, String) {
    shown_rows_in(tvs, a, b, &mut Namer::new())
}

/// `shown_rows`, with names shared with other text of the same message.
fn shown_rows_in(tvs: &Tvs, a: &Ty, b: &Ty, n: &mut Namer) -> (String, String) {
    let (pa, pb) = (tvs.row_parts(a), tvs.row_parts(b));
    type Parts = (Labels, Vec<ULabel>, Option<Ty>);
    let lone = |p: &Parts, other: &Parts| matches!(&p.2, Some(t @ Ty::Var(_)) if other.2.as_ref() != Some(t));
    let mut show = |row: &Ty, p: &Parts, other: &Parts| {
        if lone(p, other) && p.1.is_empty() {
            p.0.to_string()
        } else if lone(p, other) {
            tvs.row_text(&Ty::Row(p.0, p.1.clone(), None), n)
        } else {
            tvs.row_text(row, n)
        }
    };
    let sa = show(a, &pa, &pb);
    let sb = show(b, &pb, &pa);
    (sa, sb)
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
        .hint(
            "eq, compare, hash and show only work on types without functions; a data type that \
             holds one can declare (canonical-via g), with g giving a view without functions, \
             and is then compared through that view",
        )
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
    if code == "resolve.unknown_var" {
        let hint = match name {
            "begin" | "progn" => Some(format!(
                "alang has no `{name}`: sequence with (do E1 … En), whose value is the last one's"
            )),
            // DX1 §2: what other languages write, said the alang way, with no repair (the
            // near-miss std names `any` and `last` would be wrong).
            "and" => Some("alang has no `and`: write (if a b false)".to_string()),
            "or" => Some("alang has no `or`: write (if a true b)".to_string()),
            "list" => Some(
                "alang has no `list`: build a list with Cons … Nil, e.g. (Cons 1 (Cons 2 (Nil)))"
                    .to_string(),
            ),
            "catch" | "try" => Some(format!(
                "alang has no `{name}`: (catch-fault (fn () BODY)) gives (Ok v), or (Err (Pair code message)) if BODY faults"
            )),
            _ => None,
        };
        if let Some(h) = hint {
            return d.hint(h);
        }
    }
    match suggest(name, candidates) {
        Some(s) => d
            .hint(format!("did you mean `{s}`?"))
            .repair(alang_syntax::Repair::Rename {
                from: name.to_string(),
                to: s.to_string(),
            }),
        None => d,
    }
}

/// `d`, from checking `value`, the value of the `let` binding `name`: when it is about `name`
/// itself being unknown, the hint says a `let` can't see itself, and points a function at
/// `letrec` (LR1) and any other value at another name (`letrec` binds only functions).
pub(crate) fn let_names_itself(mut d: Diagnostic, name: &str, value: &Expr) -> Diagnostic {
    if d.code != "resolve.unknown_var" || d.message != format!("unknown variable `{name}`") {
        return d;
    }
    // The hint no longer names a single candidate (W1b fixes).
    d.repair = None;
    let mut v = value;
    while let Expr::The(_, e) = v {
        v = e;
    }
    if matches!(v, Expr::Fn(..)) {
        d.hint(format!(
            "a let binding can't see itself; for a recursive local function use (letrec (({name} (fn …))) …)"
        ))
    } else {
        d.hint("a let binding can't see itself; bind the earlier value under another name")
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

/// `merge_nested` failed on `t`: one row of it has two labels of the same effect whose arguments
/// differ (H2, U3).
pub(crate) fn duplicate_labels(tvs: &Tvs, t: &Ty, err: UnifyError, path: &AstPath) -> Diagnostic {
    let UnifyError::Mismatch(x, y) = err else {
        return unify_error(tvs, t, t, err, path);
    };
    let mut n = Namer::new();
    let ts = type_text(&tvs.to_surface(t, &mut n));
    let (xs, ys) = tvs.show_pair_in(&x, &y, &mut n);
    Diagnostic::new(
        "type.effect_mismatch",
        format!(
            "a row in {ts} has the same effect twice with different arguments ({xs} and {ys} \
             differ)"
        ),
    )
    .at_path(path)
    .actual(ts)
    .hint(ONE_LABEL_PER_NAME)
}

const ONE_LABEL_PER_NAME: &str = "a row holds one label per effect, so a handler inside this \
                                  code and the code around it must agree on the effect's \
                                  arguments, e.g. both (State Int); give them the same \
                                  arguments, or use two different effects";

/// A `handle`'s body row has its effect twice with different arguments: an enclosing handler,
/// or code around the `handle`, uses the effect with other arguments (H2, U3). Reported the same
/// whichever came first in the source.
pub(crate) fn handle_label_conflict(
    tvs: &Tvs,
    effect: &str,
    err: UnifyError,
    path: &AstPath,
) -> Diagnostic {
    let msg = match err {
        UnifyError::Mismatch(x, y) => {
            let (xs, ys) = tvs.show_pair(&x, &y);
            format!(
                "this handle's `{effect}` and the `{effect}` around it have different arguments \
                 ({xs} and {ys} differ)"
            )
        }
        // Arguments that cannot be made equal for another reason (an infinite type, say).
        _ => format!(
            "this handle's `{effect}` and the `{effect}` around it have arguments that cannot \
             be made equal"
        ),
    };
    Diagnostic::new("type.effect_mismatch", msg)
        .at_path(path)
        .hint(ONE_LABEL_PER_NAME)
}

/// A task row (H9) would hold the user label `label` (or, with `rigid`, is the rigid row
/// variable `label`): the thunk of `origin` runs on another task.
pub(crate) fn user_effect_in_task(
    origin: &str,
    label: &str,
    rigid: bool,
    path: &AstPath,
) -> Diagnostic {
    let message = if rigid {
        format!(
            "`{origin}`'s thunk runs on another task, but its effects are the row variable \
             `{label}`, which may hold user effects no handler there handles"
        )
    } else {
        format!(
            "`{origin}`'s thunk runs on another task, where no handler for {label} is installed"
        )
    };
    // A wrapper's thunk row is its call's row (H24), so the label may come from the caller.
    let hint = "handle the effect inside the thunk: (fn () (handle … )); a function that starts \
                a task with a thunk it was given shares its callers' effects with the thunk, so \
                where a user effect is in scope (such as a handle around the spawn of a given \
                thunk), call spawn, timeout or race directly";
    Diagnostic::new("type.unhandled_effect", message)
        .at_path(path)
        .hint(with_std_fs_hint(hint, !rigid && label == STD_FS, "thunk"))
}

/// The name std's Fs effect has where images mount std (at `lib.std`). This crate has no view of
/// std, so the name alone identifies it, as the store's name check does.
const STD_FS: &str = "lib.std.fs.Fs";

/// `hint`, and when `fs` (the effect left is std's Fs) how to run `what` on the real file
/// system: eval and a built main add with-real-fs on their own, a CAF or a task thunk does not.
pub(crate) fn with_std_fs_hint(hint: &str, fs: bool, what: &str) -> String {
    if fs {
        format!(
            "{hint}; for std's Fs, wrap the {what}'s body in (lib.std.fs.with-real-fs (fn () …)) \
             (eval and a built main add it themselves, a {what} does not)"
        )
    } else {
        hint.to_string()
    }
}

/// Whether the user labels `user` include std's Fs.
pub(crate) fn has_std_fs(user: &[ULabel]) -> bool {
    user.iter().any(|u| u.name == STD_FS)
}

/// Evaluating something performs the user effects `user`, which nothing can handle there (H8).
pub(crate) fn unhandled_effect(what: &str, user: &[ULabel], path: &AstPath) -> Diagnostic {
    let mut names: Vec<&str> = user.iter().map(|u| u.name.as_str()).collect();
    names.sort();
    names.dedup();
    Diagnostic::new(
        "type.unhandled_effect",
        format!(
            "evaluating {what} performs {}, which no handler handles there",
            names.join(", ")
        ),
    )
    .at_path(path)
}
