//! `Sexpr` → surface AST. Every error carries the AST path of the offending node.

use crate::ast::*;
use crate::diag::Diagnostic;
use crate::path::AstPath;
use crate::reader::{MAX_DEPTH, read_all, read_one};
use crate::sexpr::Sexpr;

/// Reserved words: never usable as variable names. `do`, `cond`, `else` and `->>` since Y1
/// (`alang_store::KEYWORDS_SINCE`); `letrec` since LR1 (`alang_store::LETREC_SINCE`). An older
/// image that uses one is refused by `migrate`.
pub const KEYWORDS: &[&str] = &[
    "fn", "let", "if", "match", "the", "quote", "splice", "data", "def", "forall", "->", ":", "_",
    "true", "false", "unit", "effect", "handle", "do", "cond", "else", "->>", "letrec",
];

/// A keyword other than `_`, which some binders allow. Where a name is expected, a keyword is
/// `parse.reserved_word` (see `reserved`), not that site's usual code: an image made before a
/// word was reserved (V7's `effect` and `handle`) then fails to migrate with that one code.
fn is_keyword(n: &str) -> bool {
    n != "_" && KEYWORDS.contains(&n)
}

/// `parse.reserved_word`: the keyword `n` cannot `what` ("be bound", "name a law", …).
#[inline(never)]
fn reserved(n: &str, what: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "parse.reserved_word",
        format!("`{n}` is a keyword and cannot {what}"),
    )
    .at_path(path)
}

/// `Int` is 63-bit because of the tagged value representation.
pub const INT_MIN: i64 = -(1 << 62);
pub const INT_MAX: i64 = (1 << 62) - 1;

/// Constructor and data type names start with an uppercase letter in their last segment
/// (`std.list.Cons`).
pub fn is_ctor_name(s: &str) -> bool {
    crate::names::last_segment(s).starts_with(|c: char| c.is_ascii_uppercase())
}

/// A variable name: not a constructor, not a keyword and no segment a hole token (TH1: names
/// starting with `?` are holes, and so would be a namespaced name's short form).
pub fn is_var_name(s: &str) -> bool {
    !is_ctor_name(s) && !KEYWORDS.contains(&s) && !crate::holes::has_hole_segment(s)
}

/// What to do about a binder with a segment starting with `?` (TH1).
const HOLE_NAME_HINT: &str =
    "names with a segment starting with ? are holes; choose a name without one";

/// `parse.bad_name` for a `what` name with a segment starting with `?` (TH1), if `n` is one.
fn hole_name(n: &str, what: &str, path: &AstPath) -> Result<(), Diagnostic> {
    if crate::holes::has_hole_segment(n) {
        return Err(bad_name(n, what, HOLE_NAME_HINT, path));
    }
    Ok(())
}

/// Type variables are plain lowercase names with no `.`.
pub fn is_type_var(s: &str) -> bool {
    !s.contains('.') && s.starts_with(|c: char| c.is_ascii_lowercase()) && !KEYWORDS.contains(&s)
}

#[inline(never)]
fn bad_form(form: &str, shape: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new("parse.bad_form", format!("malformed `{form}`"))
        .at_path(path)
        .expected(shape)
}

fn duplicate_namespace(path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "parse.duplicate_namespace",
        "a source may have one `namespace`",
    )
    .at_path(path)
}

fn bad_type_var(v: &Sexpr, path: &AstPath) -> Diagnostic {
    if let Sexpr::Symbol(n) = v
        && is_keyword(n)
    {
        return reserved(n, "be a type variable", path);
    }
    Diagnostic::new("parse.bad_type_var", "expected a lowercase type variable")
        .at_path(path)
        .actual(v.to_string())
}

thread_local! {
    /// While `spans::locate_paths` runs: each converted node's path and the `Sexpr` it came
    /// from, in conversion order (W1b fixes).
    static RECORD: std::cell::RefCell<Option<Vec<(String, *const Sexpr)>>> =
        const { std::cell::RefCell::new(None) };
}

/// Records that `s` converts at `path`, when `recording`. Out of line so the recursive
/// converters' frames stay small.
#[inline(never)]
fn note(s: &Sexpr, path: &AstPath) {
    RECORD.with(|r| {
        if let Some(v) = r.borrow_mut().as_mut() {
            v.push((path.to_string(), s as *const Sexpr));
        }
    });
}

/// Runs `f` with the recorder on, and returns what it recorded (W1b fixes).
pub(crate) fn recording<T>(f: impl FnOnce() -> T) -> (T, Vec<(String, *const Sexpr)>) {
    /// Turns the recorder off even if `f` unwinds.
    struct Off;
    impl Drop for Off {
        fn drop(&mut self) {
            RECORD.with(|r| r.borrow_mut().take());
        }
    }
    RECORD.with(|r| {
        let mut r = r.borrow_mut();
        debug_assert!(r.is_none(), "a path recorder is already running");
        *r = Some(Vec::new());
    });
    let off = Off;
    let out = f();
    let rec = RECORD.with(|r| r.borrow_mut().take()).unwrap_or_default();
    drop(off);
    (out, rec)
}

pub fn type_from(s: &Sexpr, path: &AstPath) -> Result<Type, Diagnostic> {
    note(s, path);
    let bad = || {
        Diagnostic::new("parse.bad_type", "not a valid type")
            .at_path(path)
            .actual(s.to_string())
    };
    match s {
        Sexpr::Symbol(n) if is_ctor_name(n) => Ok(Type::Con(n.clone(), vec![])),
        Sexpr::Symbol(n) if is_type_var(n) => Ok(Type::Var(n.clone())),
        Sexpr::Symbol(n) if is_keyword(n) => Err(reserved(n, "be a type variable", path)),
        Sexpr::Bracket(_) => Err(misplaced_bracket(path)),
        Sexpr::List(items) => match items.as_slice() {
            [Sexpr::Symbol(h), rest @ ..] if h == "!" => {
                let [r, t] = rest else {
                    return Err(bad_row("(! ROW TYPE)", path));
                };
                let row = row_from(r, &path.child("row"))?;
                Ok(Type::Eff(row, Box::new(type_from(t, &path.result())?)))
            }
            [Sexpr::Symbol(h), rest @ ..] if h == "->" => {
                let Some((res, args)) = rest.split_last() else {
                    return Err(bad_form("->", "(-> ARG ... RESULT)", path));
                };
                let args = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| type_from(a, &path.arg(i)))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Type::Fun(args, Box::new(type_from(res, &path.result())?)))
            }
            [Sexpr::Symbol(h), rest @ ..] if h == "forall" => {
                let shape = "(forall (a ...) TYPE)";
                let [Sexpr::List(vars), body] = rest else {
                    return Err(bad_form("forall", shape, path));
                };
                if vars.is_empty() {
                    return Err(bad_form("forall", shape, path));
                }
                let mut names = Vec::new();
                for (i, v) in vars.iter().enumerate() {
                    match v {
                        Sexpr::Symbol(n) if is_type_var(n) => names.push(n.clone()),
                        _ => return Err(bad_type_var(v, &path.var(i))),
                    }
                }
                Ok(Type::Forall(
                    names,
                    Box::new(type_from(body, &path.body())?),
                ))
            }
            [Sexpr::Symbol(h), args @ ..] if is_ctor_name(h) && !args.is_empty() => {
                let args = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| type_arg_from(a, &path.arg(i)))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Type::Con(h.clone(), args))
            }
            _ => Err(bad()),
        },
        _ => Err(bad()),
    }
}

/// An argument of a type application: a type, or a row written `[…]` (`(Handler [io | e])`).
fn type_arg_from(s: &Sexpr, path: &AstPath) -> Result<Type, Diagnostic> {
    note(s, path);
    match s {
        Sexpr::Bracket(_) => Ok(Type::Row(row_from(s, path)?)),
        _ => type_from(s, path),
    }
}

#[inline(never)]
fn bad_row(shape: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "parse.bad_row",
        format!("not a valid effect row: expected {shape}"),
    )
    .at_path(path)
    .hint(
        "write [], [io st], [io (State Int) | e] or a row variable e; builtin labels are io st exn \
         div async, and user effects are written Log or (State Int)",
    )
}

#[inline(never)]
fn misplaced_bracket(path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "parse.misplaced_bracket",
        "brackets only write effect rows, as in (! [io] T)",
    )
    .at_path(path)
}

/// `[]`, `[l ...]`, `[l ... | v]` (at least one label before `|`), or a bare row variable `v`.
/// A label is a lowercase symbol (a builtin label), an uppercase symbol (a user effect) or a list
/// `(Effect ARG ...)` (a user effect applied to types). Each name appears at most once; which
/// labels exist is the checker's business (`type.unknown_effect`).
fn row_from(s: &Sexpr, path: &AstPath) -> Result<EffRow, Diagnostic> {
    note(s, path);
    let shape = "[LABEL ...], [LABEL ... | VAR] or VAR";
    match s {
        Sexpr::Symbol(v) if is_type_var(v) => Ok(EffRow {
            labels: vec![],
            tail: Some(v.clone()),
        }),
        Sexpr::Symbol(v) if is_keyword(v) => Err(reserved(v, "be a row variable", path)),
        Sexpr::Bracket(items) => {
            let mut labels: Vec<EffLabel> = Vec::new();
            let mut tail = None;
            let mut it = items.iter();
            let fresh = |labels: &[EffLabel], n: &str| labels.iter().all(|l| l.name() != n);
            while let Some(x) = it.next() {
                match x {
                    Sexpr::Symbol(bar) if bar == "|" => {
                        let (Some(Sexpr::Symbol(v)), None) = (it.next(), it.next()) else {
                            return Err(bad_row(shape, path));
                        };
                        if is_keyword(v) {
                            return Err(reserved(v, "be a row variable", path));
                        }
                        if labels.is_empty() || !is_type_var(v) {
                            return Err(bad_row(shape, path));
                        }
                        tail = Some(v.clone());
                    }
                    Sexpr::Symbol(l) if is_type_var(l) && fresh(&labels, l) => {
                        labels.push(EffLabel::Builtin(l.clone()))
                    }
                    Sexpr::Symbol(l) if is_ctor_name(l) && fresh(&labels, l) => {
                        labels.push(EffLabel::User(l.clone(), vec![]))
                    }
                    Sexpr::List(parts) => match parts.as_slice() {
                        [Sexpr::Symbol(l), args @ ..]
                            if is_ctor_name(l) && !args.is_empty() && fresh(&labels, l) =>
                        {
                            let lpath = path.indexed("label", labels.len());
                            let args = args
                                .iter()
                                .enumerate()
                                .map(|(j, a)| type_from(a, &lpath.arg(j)))
                                .collect::<Result<Vec<_>, _>>()?;
                            labels.push(EffLabel::User(l.clone(), args));
                        }
                        _ => return Err(bad_row(shape, path)),
                    },
                    Sexpr::Symbol(l) if is_keyword(l) => {
                        return Err(reserved(l, "be an effect label", path));
                    }
                    _ => return Err(bad_row(shape, path)),
                }
            }
            Ok(EffRow { labels, tail })
        }
        _ => Err(bad_row(shape, path)),
    }
}

fn check_int(n: i64, path: &AstPath) -> Result<i64, Diagnostic> {
    if (INT_MIN..=INT_MAX).contains(&n) {
        Ok(n)
    } else {
        Err(Diagnostic::new(
            "parse.int_out_of_range",
            format!("{n} does not fit in a 63-bit Int"),
        )
        .at_path(path)
        .expected(format!("{INT_MIN}..={INT_MAX}")))
    }
}

fn bare_ctor(n: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "parse.bare_constructor",
        format!("constructor `{n}` must be applied"),
    )
    .at_path(path)
    .hint(format!("write ({n})"))
}

fn bx(e: Expr) -> Box<Expr> {
    Box::new(e)
}

/// The most arms one `match`, or constructors one `data`, may have.
pub const MAX_WIDTH: usize = 1024;

#[inline(never)]
fn too_deep(path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "parse.too_deep",
        "expression is nested too deeply once desugared",
    )
    .at_path(path)
    .hint(format!(
        "each binding of a `let`, parameter of a `fn` and argument of an application nests one \
         level; the maximum is {MAX_DEPTH}. Split it into smaller definitions"
    ))
}

#[inline(never)]
fn too_large(what: String, path: &AstPath) -> Diagnostic {
    Diagnostic::new("parse.too_large", what)
        .at_path(path)
        .hint(format!(
            "the maximum is {MAX_WIDTH}; split it into smaller pieces"
        ))
}

/// Converts an expression. Its desugared nesting depth is bounded by [`MAX_DEPTH`]: a `let`
/// with N bindings, a `fn` with N parameters and an application to N arguments each desugar to N
/// nested nodes, so they count N levels, not one.
///
/// Its holes are numbered 1.. in pre-order once it is converted (TH1, `number_holes`).
pub fn expr_from(s: &Sexpr, path: &AstPath) -> Result<Expr, Diagnostic> {
    let mut e = expr_at(s, path, 0)?;
    crate::holes::number_holes(&mut e);
    Ok(e)
}

// `expr_at` is on the recursion path for every nested expression. Debug-build frames are large
// (every `Diagnostic` temporary gets its own slot), so the leaf cases and each special form live in
// separate functions; that keeps the recursive frames small enough for deeply nested literals.
// `d` is the desugared depth of `s`.
fn expr_at(s: &Sexpr, path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    note(s, path);
    if d > MAX_DEPTH {
        return Err(too_deep(path));
    }
    match s {
        Sexpr::Int(n) => Ok(Expr::Lit(Lit::Int(check_int(*n, path)?))),
        Sexpr::Float(x) => Ok(Expr::Lit(Lit::Float(*x))),
        Sexpr::Str(v) => Ok(Expr::Lit(Lit::Str(v.clone()))),
        Sexpr::Char(c) => Ok(Expr::Lit(Lit::Char(*c))),
        Sexpr::Bytes(b) => Ok(Expr::Lit(Lit::Bytes(b.clone()))),
        Sexpr::Symbol(n) => symbol_expr(n, path),
        Sexpr::List(items) => list_expr(items, path, d),
        Sexpr::Bracket(_) => bracket_expr(path),
    }
}

/// Kept out of `expr_at` so its `Diagnostic` temporary doesn't grow the recursive frame.
#[inline(never)]
fn bracket_expr(path: &AstPath) -> Result<Expr, Diagnostic> {
    Err(misplaced_bracket(path))
}

#[inline(never)]
fn symbol_expr(n: &str, path: &AstPath) -> Result<Expr, Diagnostic> {
    match n {
        "true" => Ok(Expr::Lit(Lit::Bool(true))),
        "false" => Ok(Expr::Lit(Lit::Bool(false))),
        "unit" => Ok(Expr::Lit(Lit::Unit)),
        _ if crate::holes::is_hole_token(n) => hole_expr(n, path),
        _ if crate::holes::has_hole_segment(n) => Err(Diagnostic::new(
            "parse.bad_hole",
            format!("`{n}` is not a hole, and no name: a segment starts with ?"),
        )
        .at_path(path)
        .hint("write ? or ?name for a hole; names have no segment starting with ?")),
        _ if is_ctor_name(n) => Err(bare_ctor(n, path)),
        _ if is_var_name(n) => Ok(Expr::Var(n.to_string())),
        _ => Err(Diagnostic::new(
            "parse.reserved_word",
            format!("`{n}` is a keyword and cannot be used as a value"),
        )
        .at_path(path)),
    }
}

/// `?` or `?name`. Its index is set by `number_holes` once the whole expression is converted.
#[inline(never)]
fn hole_expr(n: &str, path: &AstPath) -> Result<Expr, Diagnostic> {
    match &n[1..] {
        "" => Ok(Expr::Hole(Hole {
            name: None,
            index: 0,
        })),
        name if crate::holes::hole_name_ok(name) => Ok(Expr::Hole(Hole {
            name: Some(name.to_string()),
            index: 0,
        })),
        _ => Err(
            Diagnostic::new("parse.bad_hole", format!("`{n}` is not a hole"))
                .at_path(path)
                .expected("? or ?name, name a lowercase variable name")
                .hint(
                    "write ? for an anonymous hole or ?name for a named one; fill refers to anonymous holes by number",
                ),
        ),
    }
}

/// `parse.misplaced_hole`: a hole outside a definition body (TH1).
#[inline(never)]
fn misplaced_hole(h: &Hole, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "parse.misplaced_hole",
        format!(
            "hole `{}` is not allowed here: holes go in definition bodies",
            h.label()
        ),
    )
    .at_path(path)
    .actual(h.label())
    .hint("write the property in full; put holes only in (def …) bodies")
}

/// A spec row's or law's body: an expression with no holes (TH1).
fn hole_free_body(s: &Sexpr, path: &AstPath) -> Result<Expr, Diagnostic> {
    let body = expr_from(s, path)?;
    if let Some(h) = crate::holes::holes_in(&body).first() {
        return Err(misplaced_hole(h, path));
    }
    Ok(body)
}

fn list_expr(items: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    match items {
        [] => Err(empty_list(path)),
        [Sexpr::Symbol(h), rest @ ..] if h == "fn" => fn_from(rest, path, d),
        [Sexpr::Symbol(h), rest @ ..] if h == "let" => let_from(rest, path, d),
        [Sexpr::Symbol(h), rest @ ..] if h == "letrec" => letrec_from(rest, path, d),
        [Sexpr::Symbol(h), rest @ ..] if h == "do" => do_from(rest, path, d),
        [Sexpr::Symbol(h), rest @ ..] if h == "cond" => cond_from(rest, path, d),
        [Sexpr::Symbol(h), rest @ ..] if h == "->>" => thread_from(rest, path, d),
        [Sexpr::Symbol(h), rest @ ..] if h == "match" => match_from(rest, path, d),
        [Sexpr::Symbol(h), rest @ ..] if h == "if" => if_from(rest, path, d),
        [Sexpr::Symbol(h), rest @ ..] if h == "the" => the_from(rest, path, d),
        [Sexpr::Symbol(h), rest @ ..] if h == "quote" => quote_from(rest, path, d),
        [Sexpr::Symbol(h), rest @ ..] if h == "splice" => splice_from(rest, path, d),
        [Sexpr::Symbol(h), rest @ ..] if h == "handle" => handle_from(rest, path, d),
        [Sexpr::Symbol(h), rest @ ..] if is_ctor_name(h) => ctor_from(h, rest, path, d),
        [head, rest @ ..] => app_from(head, rest, path, d),
    }
}

fn quote_from(rest: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    match rest {
        [e] => Ok(Expr::Quote(bx(expr_at(e, &path.quoted(), d + 1)?))),
        _ => Err(bad_form("quote", "(quote EXPR)", path)),
    }
}

fn splice_from(rest: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    match rest {
        [e] => Ok(Expr::Splice(bx(expr_at(e, &path.spliced(), d + 1)?))),
        _ => Err(bad_form("splice", "(splice EXPR)", path)),
    }
}

const CLAUSE_SHAPE: &str = "(OP (ARG ... resume) EXPR)";
const RETURN_SHAPE: &str = "(return (x) EXPR)";
const HANDLE_SHAPE: &str = "(handle BODY (OP (ARG ... resume) EXPR) ... [(return (x) EXPR)])";

/// A handler clause's binder at `path`: a variable name or `_`. A keyword is
/// `parse.reserved_word`; a hole token is `bad()`'s code with `hole_binder`'s message; anything
/// else is `bad()`.
fn binder<'a>(
    s: &'a Sexpr,
    path: &AstPath,
    bad: impl Fn() -> Diagnostic,
) -> Result<&'a str, Diagnostic> {
    match s {
        Sexpr::Symbol(n) if is_var_name(n) || n == "_" => Ok(n),
        Sexpr::Symbol(n) if is_keyword(n) => Err(reserved(n, "be bound", path)),
        Sexpr::Symbol(n) if crate::holes::is_hole_token(n) => {
            Err(hole_binder(&bad().code, n, path))
        }
        _ => Err(bad()),
    }
}

/// `code`: the hole token `n` where a name is bound (TH1). Names starting with `?` are holes.
#[inline(never)]
fn hole_binder(code: &str, n: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new(code, format!("`{n}` is a hole and cannot be bound"))
        .at_path(path)
        .hint("names starting with ? are holes; bind a plain lowercase name")
}

/// `(handle BODY CLAUSE ... [(return (x) EXPR)])`. A clause `(OP (A1 ... An K) EXPR)` desugars
/// to n + 1 nested lambdas, so its body is that many levels down.
fn handle_from(rest: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    let [body, items @ ..] = rest else {
        return Err(bad_form("handle", HANDLE_SHAPE, path));
    };
    if items.len() > MAX_WIDTH {
        return Err(too_large(
            format!("this `handle` has {} clauses", items.len()),
            path,
        ));
    }
    let body = expr_at(body, &path.handled(), d + 1)?;
    let mut clauses = Vec::new();
    let mut ret = None;
    for (i, item) in items.iter().enumerate() {
        let head = match item {
            Sexpr::List(parts) => parts.first(),
            _ => None,
        };
        // The head alone decides: every malformed `(return …)` is reported as a return clause.
        if matches!(head, Some(Sexpr::Symbol(h)) if h == "return") {
            let rpath = path.ret();
            let bad = || bad_form("return", RETURN_SHAPE, &rpath);
            let Sexpr::List(parts) = item else {
                return Err(bad());
            };
            let [_, Sexpr::List(names), e] = parts.as_slice() else {
                return Err(bad());
            };
            let [x] = names.as_slice() else {
                return Err(bad());
            };
            let x = binder(x, &rpath.param(0), bad)?;
            if i + 1 != items.len() {
                let again = items[i + 1..].iter().any(|it| {
                    matches!(it, Sexpr::List(p) if matches!(p.first(), Some(Sexpr::Symbol(h)) if h == "return"))
                });
                let message = if again {
                    "a `handle` has at most one `return` clause"
                } else {
                    "`return` must be the last clause of a `handle`"
                };
                return Err(Diagnostic::new("parse.bad_form", message)
                    .at_path(&rpath)
                    .expected(HANDLE_SHAPE));
            }
            ret = Some(RetClause {
                param: x.to_string(),
                body: expr_at(e, &rpath.clause_body(), d + 1)?,
            });
            continue;
        }
        let cpath = path.clause(i);
        let bad = || bad_form("handle", CLAUSE_SHAPE, &cpath);
        let Sexpr::List(parts) = item else {
            return Err(bad());
        };
        // `((op a k) BODY)`: the op and its binders written as one pattern (DX1 §2).
        if let [Sexpr::List(head), _] = parts.as_slice()
            && let [Sexpr::Symbol(op), args @ ..] = head.as_slice()
            && is_var_name(op)
            && !args.is_empty()
        {
            let args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
            let args = args.join(" ");
            return Err(bad().hint(format!(
                "write ({op} ({args}) BODY), not (({op} {args}) BODY)"
            )));
        }
        let [Sexpr::Symbol(op), Sexpr::List(names), e] = parts.as_slice() else {
            return Err(bad());
        };
        if is_keyword(op) {
            return Err(reserved(op, "name an operation", &cpath));
        }
        if !is_var_name(op) || names.is_empty() {
            return Err(bad());
        }
        let mut binders: Vec<String> = Vec::with_capacity(names.len());
        for (j, n) in names.iter().enumerate() {
            let n = binder(n, &cpath.param(j), bad)?;
            if n != "_" && binders.iter().any(|b| b == n) {
                return Err(Diagnostic::new(
                    "resolve.duplicate_binding",
                    format!("`{n}` is bound twice"),
                )
                .at_path(&cpath.param(j)));
            }
            binders.push(n.to_string());
        }
        let resume = binders.pop().expect("a clause has its resumption");
        let body = expr_at(e, &cpath.clause_body(), d + 1 + names.len())?;
        clauses.push(Clause {
            op: op.clone(),
            params: binders,
            resume,
            body,
        });
    }
    Ok(Expr::Handle(Box::new(Handle { body, clauses, ret })))
}

// `thread_open` reproduces these paths and depths for `->>`; keep them in step (sugar.rs proptest).
fn ctor_from(name: &str, args: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    let mut out = Vec::with_capacity(args.len());
    for (i, a) in args.iter().enumerate() {
        out.push(expr_at(a, &path.arg(i), d + 1)?);
    }
    Ok(Expr::Ctor(name.to_string(), out))
}

/// `(f a1 ... aN)` desugars to N nested applications: `aN` is one level down, `a1` and `f` are
/// N levels down.
// `thread_open` reproduces these paths and depths for `->>`; keep them in step (sugar.rs proptest).
fn app_from(head: &Sexpr, args: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    let n = args.len().max(1);
    // An explicit loop (not `map().collect()`): iterator adapter frames are large in debug builds
    // and this sits on the recursion path for nested applications.
    let mut out = Vec::with_capacity(args.len());
    for (i, a) in args.iter().enumerate() {
        out.push(expr_at(a, &path.arg(i), d + n - i)?);
    }
    Ok(Expr::App(bx(expr_at(head, &path.head(), d + n)?), out))
}

#[inline(never)]
fn empty_list(path: &AstPath) -> Diagnostic {
    Diagnostic::new("parse.empty_list", "() is not an expression")
        .at_path(path)
        .hint("use `unit` for the unit value")
}

fn if_from(rest: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    match rest {
        [c, t, e] => Ok(Expr::If(
            bx(expr_at(c, &path.cond(), d + 1)?),
            bx(expr_at(t, &path.then_branch(), d + 1)?),
            bx(expr_at(e, &path.else_branch(), d + 1)?),
        )),
        _ => Err(bad_form("if", "(if COND THEN ELSE)", path)),
    }
}

fn the_from(rest: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    match rest {
        [t, e] => Ok(Expr::The(
            Box::new(type_from(t, &path.ann())?),
            bx(expr_at(e, &path.expr(), d + 1)?),
        )),
        _ => Err(bad_form("the", "(the TYPE EXPR)", path)),
    }
}

/// `parse.reserved_word` for a keyword, `parse.bad_param` otherwise. Out of line: `fn_from`
/// is on the recursion's path, so its frame stays small.
#[inline(never)]
fn bad_param(p: &Sexpr, path: &AstPath) -> Diagnostic {
    match p {
        Sexpr::Symbol(n) if is_keyword(n) => reserved(n, "be bound", path),
        Sexpr::Symbol(n) if crate::holes::is_hole_token(n) => {
            hole_binder("parse.bad_param", n, path)
        }
        _ => Diagnostic::new("parse.bad_param", "expected a parameter name")
            .at_path(path)
            .actual(p.to_string()),
    }
}

/// `(fn (p1 ... pN) body)` desugars to N nested lambdas.
fn fn_from(rest: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    let [Sexpr::List(params), body] = rest else {
        return Err(bad_form("fn", "(fn (PARAM ...) BODY)", path));
    };
    let mut names = Vec::new();
    for (i, p) in params.iter().enumerate() {
        match p {
            Sexpr::Symbol(n) if is_var_name(n) || n == "_" => names.push(n.clone()),
            _ => return Err(bad_param(p, &path.param(i))),
        }
    }
    let depth = d + names.len().max(1);
    Ok(Expr::Fn(names, bx(expr_at(body, &path.fn_body(), depth)?)))
}

/// `parse.bad_form` for an empty `(do)`.
#[inline(never)]
fn empty_do(path: &AstPath) -> Diagnostic {
    bad_form("do", "(do EXPR ... EXPR)", path)
        .hint("`do` needs at least one expression; its value is the last one's")
}

const COND_SHAPE: &str = "(cond (TEST EXPR) ... (else EXPR))";

/// `cond`'s validated `(TEST EXPR)` clauses and its `else` body.
type CondParts<'a> = (Vec<(&'a Sexpr, &'a Sexpr)>, &'a Sexpr);

/// `parse.bad_form` for `cond` at `path`, with `hint`.
#[inline(never)]
fn bad_cond(expected: &str, hint: &'static str, path: &AstPath) -> Diagnostic {
    bad_form("cond", expected, path).hint(hint)
}

/// `Some(Some(e))` for a well-formed `(else e)` clause, `Some(None)` for a malformed `else`,
/// `None` for any other clause.
fn else_body(c: &Sexpr) -> Option<Option<&Sexpr>> {
    match c {
        Sexpr::List(p) => match p.as_slice() {
            [Sexpr::Symbol(h), e] if h == "else" => Some(Some(e)),
            [Sexpr::Symbol(h), ..] if h == "else" => Some(None),
            _ => None,
        },
        _ => None,
    }
}

/// `cond`'s shape pass: its `(TEST EXPR)` clauses and the `else` body, or the first shape
/// error. Clause i is at `path` + `/else` x i; the error path is the offending clause's.
#[inline(never)]
fn cond_clauses<'a>(rest: &'a [Sexpr], path: &AstPath) -> Result<CondParts<'a>, Diagnostic> {
    let Some((last, clauses)) = rest.split_last() else {
        return Err(bad_cond(
            COND_SHAPE,
            "a `cond` ends with an (else EXPR) clause",
            path,
        ));
    };
    let mut at = path.clone();
    let mut pairs = Vec::with_capacity(clauses.len());
    let mut i = 0;
    while i < clauses.len() {
        let c = &clauses[i];
        if else_body(c).is_some() {
            return Err(bad_cond(COND_SHAPE, "`else` must be the last clause", &at));
        }
        match c {
            Sexpr::List(p) if p.len() == 2 => pairs.push((&p[0], &p[1])),
            Sexpr::List(p) if p.len() > 2 => {
                return Err(bad_cond(
                    "(TEST EXPR)",
                    "each clause is (TEST EXPR); wrap several expressions in (do ...)",
                    &at,
                ));
            }
            _ => {
                return Err(bad_cond(
                    "(TEST EXPR)",
                    "each clause is a parenthesised (TEST EXPR) pair",
                    &at,
                ));
            }
        }
        at = at.else_branch();
        i += 1;
    }
    match else_body(last) {
        Some(Some(e)) => Ok((pairs, e)),
        Some(None) => Err(bad_cond(
            "(else EXPR)",
            "the last clause is (else EXPR)",
            &at,
        )),
        None => Err(bad_cond(
            COND_SHAPE,
            "a `cond` needs a final (else EXPR) clause, so every case has a value; write \
             (else (panic \"...\")) for a case that can't happen",
            &at,
        )),
    }
}

/// `(cond (t1 e1) ... (tk ek) (else e))` (Y1): `(if t1 e1 (if ... (if tk ek e)))`. Clause i
/// is at `path` + `/else` x i; `else` is required, so a `cond` is total like `if`. Shape
/// errors are reported first, then the clauses' contents in source order, then the else body.
fn cond_from(rest: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    let (pairs, otherwise) = cond_clauses(rest, path)?;
    let mut at = path.clone();
    let mut converted = Vec::with_capacity(pairs.len());
    let mut i = 0;
    while i < pairs.len() {
        let (t, e) = pairs[i];
        converted.push((
            expr_at(t, &at.cond(), d + 1 + i)?,
            expr_at(e, &at.then_branch(), d + 1 + i)?,
        ));
        at = at.else_branch();
        i += 1;
    }
    let mut out = expr_at(otherwise, &at, d + pairs.len())?;
    while let Some((t, e)) = converted.pop() {
        out = Expr::If(bx(t), bx(e), bx(out));
    }
    Ok(out)
}

/// `(do e1 ... en)` (Y1): `en` when n = 1, else one `let` of n-1 `_` bindings, the shape
/// `(let ((_ e1) ... (_ en-1)) en)` parses to, so paths are `bind[i]` and `let-body` and depth
/// counts as that `let`'s.
fn do_from(rest: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    let Some((last, init)) = rest.split_last() else {
        return Err(empty_do(path));
    };
    if init.is_empty() {
        return expr_at(last, path, d);
    }
    let mut out = Vec::with_capacity(init.len());
    for (i, e) in init.iter().enumerate() {
        out.push(("_".to_string(), expr_at(e, &path.bind(i), d + 1 + i)?));
    }
    Ok(Expr::Let(
        out,
        bx(expr_at(last, &path.let_body(), d + init.len())?),
    ))
}

/// `(let ((n1 e1) ... (nN eN)) body)` desugars to N nested lets: `ei` is i levels down and the
/// body N levels down.
fn let_from(rest: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    let shape = "(let ((NAME EXPR) ...) BODY)";
    let [Sexpr::List(binds), body] = rest else {
        return Err(bad_form("let", shape, path));
    };
    if binds.is_empty() {
        return Err(bad_form("let", shape, path));
    }
    let mut out = Vec::new();
    for (i, b) in binds.iter().enumerate() {
        let bpath = path.bind(i);
        let pair = match b {
            Sexpr::List(pair) => match pair.as_slice() {
                [Sexpr::Symbol(n), e] if is_var_name(n) || n == "_" || is_keyword(n) => {
                    Some((n, e))
                }
                _ => None,
            },
            _ => None,
        };
        let Some((n, e)) = pair else {
            return Err(bad_form("let", shape, &bpath));
        };
        if is_keyword(n) {
            return Err(reserved(n, "be bound", &bpath));
        }
        out.push((n.clone(), expr_at(e, &bpath, d + 1 + i)?));
    }
    Ok(Expr::Let(
        out,
        bx(expr_at(body, &path.let_body(), d + binds.len())?),
    ))
}

/// `parse.bad_letrec`: a letrec binding that is not a named function (LR1).
#[inline(never)]
fn bad_letrec(what: &str, hint: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "parse.bad_letrec",
        format!("a letrec binding must be a function: {what}"),
    )
    .at_path(path)
    .expected("(NAME (fn (PARAM ...) BODY)) or (NAME : TYPE (fn ...))")
    .hint(hint)
}

/// `(letrec ((f (fn …)) (g : T (fn …)) …) body)` (LR1). Each value is at `bind[i]` and one
/// level down, its annotation at `bind[i]/type`, the body at `let-body` one level down.
fn letrec_from(rest: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    let shape = "(letrec ((NAME (fn (PARAM ...) BODY)) ...) BODY)";
    let [Sexpr::List(binds), body] = rest else {
        return Err(bad_form("letrec", shape, path));
    };
    if binds.is_empty() {
        return Err(bad_form("letrec", shape, path));
    }
    if binds.len() > MAX_WIDTH {
        return Err(too_large(
            format!("this `letrec` has {} bindings", binds.len()),
            path,
        ));
    }
    let mut out: Vec<RecBind> = Vec::with_capacity(binds.len());
    for (i, b) in binds.iter().enumerate() {
        let bpath = path.bind(i);
        let Sexpr::List(parts) = b else {
            return Err(bad_form("letrec", shape, &bpath));
        };
        let (n, ann, e) = match parts.as_slice() {
            [Sexpr::Symbol(n), e] => (n, None, e),
            [Sexpr::Symbol(n), Sexpr::Symbol(c), t, e] if c == ":" => (n, Some(t), e),
            _ => return Err(bad_form("letrec", shape, &bpath)),
        };
        if is_keyword(n) {
            return Err(reserved(n, "be bound", &bpath));
        }
        if n == "_" {
            return Err(bad_letrec(
                "it needs a name",
                "name each letrec function: (NAME (fn …))",
                &bpath,
            ));
        }
        if !is_var_name(n) {
            return Err(bad_letrec(
                &format!("its name `{n}` must be a variable name (lowercase)"),
                if crate::holes::is_hole_token(n) {
                    "names starting with ? are holes; name each letrec function with a plain lowercase name"
                } else {
                    "name each letrec function with a lowercase name: (NAME (fn …))"
                },
                &bpath,
            ));
        }
        if out.iter().any(|r| &r.name == n) {
            return Err(Diagnostic::new(
                "resolve.duplicate_binding",
                format!("`{n}` is bound twice"),
            )
            .at_path(&bpath));
        }
        let ann = ann.map(|t| type_from(t, &bpath.ty())).transpose()?;
        // The value's shape is checked before it is converted, so a malformed non-`fn` value is
        // refused as a letrec binding rather than by its own form.
        let head = match e {
            Sexpr::List(items) => match items.first() {
                Some(Sexpr::Symbol(h)) => Some(h.as_str()),
                _ => None,
            },
            _ => None,
        };
        match head {
            Some("fn") => {}
            Some("the") => {
                return Err(bad_letrec(
                    "this one is annotated with `the`",
                    "annotate a letrec binding as (NAME : TYPE (fn …))",
                    &bpath,
                ));
            }
            _ => {
                return Err(bad_letrec(
                    "this one is a value",
                    "letrec binds functions; use let for values",
                    &bpath,
                ));
            }
        }
        let value = expr_at(e, &bpath, d + 1)?;
        out.push(RecBind {
            name: n.clone(),
            ann,
            value,
        });
    }
    let body = expr_at(body, &path.let_body(), d + 1)?;
    Ok(Expr::LetRec(Box::new(LetRec { binds: out, body })))
}

fn match_from(rest: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    let shape = "(match EXPR (PATTERN EXPR) ...)";
    let [scrut, arms @ ..] = rest else {
        return Err(bad_form("match", shape, path));
    };
    if arms.is_empty() {
        return Err(bad_form("match", shape, path));
    }
    if arms.len() > MAX_WIDTH {
        return Err(too_large(
            format!("this `match` has {} arms", arms.len()),
            path,
        ));
    }
    let scrut = expr_at(scrut, &path.scrutinee(), d + 1)?;
    let mut out = Vec::new();
    for (i, a) in arms.iter().enumerate() {
        let apath = path.arm(i);
        let Sexpr::List(pair) = a else {
            return Err(bad_form("match", shape, &apath));
        };
        let [p, r] = pair.as_slice() else {
            return Err(bad_form("match", shape, &apath));
        };
        out.push(Arm {
            pat: pattern_from(p, &apath.pat())?,
            rhs: expr_at(r, &apath.rhs(), d + 1)?,
        });
    }
    Ok(Expr::Match(bx(scrut), out))
}

pub fn pattern_from(s: &Sexpr, path: &AstPath) -> Result<Pattern, Diagnostic> {
    note(s, path);
    match s {
        Sexpr::Symbol(n) => match n.as_str() {
            "_" => Ok(Pattern::Wild),
            "true" => Ok(Pattern::Lit(Lit::Bool(true))),
            "false" => Ok(Pattern::Lit(Lit::Bool(false))),
            "unit" => Ok(Pattern::Lit(Lit::Unit)),
            _ if is_ctor_name(n) => Err(bare_ctor(n, path)),
            _ if is_var_name(n) => Ok(Pattern::Var(n.clone())),
            _ if crate::holes::is_hole_token(n) => Err(hole_binder("parse.bad_pattern", n, path)),
            _ => Err(reserved(n, "be bound", path)),
        },
        Sexpr::Int(n) => Ok(Pattern::Lit(Lit::Int(check_int(*n, path)?))),
        Sexpr::Str(v) => Ok(Pattern::Lit(Lit::Str(v.clone()))),
        Sexpr::Char(c) => Ok(Pattern::Lit(Lit::Char(*c))),
        Sexpr::Bytes(b) => Ok(Pattern::Lit(Lit::Bytes(b.clone()))),
        Sexpr::Bracket(_) => Err(misplaced_bracket(path)),
        Sexpr::Float(_) => Err(Diagnostic::new(
            "parse.float_pattern",
            "float literals cannot be matched",
        )
        .at_path(path)
        .hint("compare floats with `compare` instead")),
        Sexpr::List(items) => match items.as_slice() {
            [Sexpr::Symbol(h), fields @ ..] if is_ctor_name(h) => {
                let fields = fields
                    .iter()
                    .enumerate()
                    .map(|(i, f)| pattern_from(f, &path.field(i)))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Pattern::Ctor(h.clone(), fields))
            }
            _ => Err(Diagnostic::new("parse.bad_pattern", "expected a pattern")
                .at_path(path)
                .expected("_, a variable, a literal, or (Ctor PATTERN ...)")
                .actual(s.to_string())),
        },
    }
}

/// Parses a whole program, reporting every malformed top-level form (not just the first).
pub fn parse_program(src: &str) -> Result<Vec<TopLevel>, Vec<Diagnostic>> {
    let forms = read_all(src).map_err(|d| vec![d])?;
    let mut out = Vec::new();
    let mut errs = Vec::new();
    for (i, f) in forms.iter().enumerate() {
        match toplevel_from(f, i) {
            Ok(t) => out.push(t),
            Err(e) => errs.push(e),
        }
    }
    if errs.is_empty() { Ok(out) } else { Err(errs) }
}

/// `(namespace NS)` (`true`) or `(use NS)` (`false`), when `s` is one of those forms.
fn directive_from(s: &Sexpr, index: usize) -> Option<Result<(bool, Name), Diagnostic>> {
    let Sexpr::List(items) = s else { return None };
    let [Sexpr::Symbol(k), rest @ ..] = items.as_slice() else {
        return None;
    };
    if k != "namespace" && k != "use" {
        return None;
    }
    let path = AstPath::root(format!("form[{index}]"));
    Some(match rest {
        [Sexpr::Symbol(ns)] if !KEYWORDS.contains(&ns.as_str()) => {
            hole_name(ns, "namespace", &path).map(|()| (k == "namespace", ns.clone()))
        }
        _ => Err(bad_form(k, &format!("({k} NAMESPACE)"), &path)),
    })
}

/// Parses a `define`/`update` source: optional directives, then top-level forms. Reports every
/// malformed form, as `parse_program` does.
pub fn parse_batch(src: &str) -> Result<Batch, Vec<Diagnostic>> {
    let sexprs = read_all(src).map_err(|d| vec![d])?;
    let mut directives = Directives::default();
    let mut forms = Vec::new();
    let mut errs = Vec::new();
    let mut seen_form = false;
    for (i, s) in sexprs.iter().enumerate() {
        let path = AstPath::root(format!("form[{i}]"));
        match directive_from(s, i) {
            Some(Ok(_)) if seen_form => errs.push(
                Diagnostic::new(
                    "parse.misplaced_directive",
                    "directives must come before every form",
                )
                .at_path(&path)
                .hint("move `namespace` and `use` to the top of the source"),
            ),
            Some(Ok((true, ns))) => {
                if directives.namespace.is_some() {
                    errs.push(duplicate_namespace(&path));
                } else {
                    directives.namespace = Some(ns);
                }
            }
            Some(Ok((false, ns))) => directives.uses.push(ns),
            Some(Err(e)) => errs.push(e),
            None => {
                seen_form = true;
                match form_from(s, i) {
                    Ok(t) => forms.push(t),
                    Err(e) => errs.push(e),
                }
            }
        }
    }
    if errs.is_empty() {
        Ok(Batch { directives, forms })
    } else {
        Err(errs)
    }
}

/// Parses an `eval`/`typeof` source: optional directives, then exactly one expression. A form
/// counts as a directive only when something follows it, so `(use x)` alone is a call.
pub fn parse_eval(src: &str) -> Result<(Directives, Expr), Diagnostic> {
    let sexprs = read_one(src)?;
    let mut d = Directives::default();
    let mut rest = sexprs.as_slice();
    let mut i = 0;
    while rest.len() > 1 {
        match directive_from(&rest[0], i) {
            Some(Ok((true, ns))) => {
                if d.namespace.replace(ns).is_some() {
                    return Err(duplicate_namespace(&AstPath::root(format!("form[{i}]"))));
                }
            }
            Some(Ok((false, ns))) => d.uses.push(ns),
            Some(Err(e)) => return Err(e),
            None => break,
        }
        rest = &rest[1..];
        i += 1;
    }
    match rest {
        [e] => Ok((d, expr_from(e, &AstPath::root("expr"))?)),
        _ => Err(Diagnostic::new(
            "parse.expected_one_expr",
            format!("expected exactly one expression, found {}", rest.len()),
        )),
    }
}

/// Parses top-level forms, including `spec` and `law`. The store reads stored spec and law forms
/// with it; `define` and `update` read their sources with `parse_batch`.
pub fn parse_forms(src: &str) -> Result<Vec<Form>, Vec<Diagnostic>> {
    let forms = read_all(src).map_err(|d| vec![d])?;
    let mut out = Vec::new();
    let mut errs = Vec::new();
    for (i, f) in forms.iter().enumerate() {
        match form_from(f, i) {
            Ok(t) => out.push(t),
            Err(e) => errs.push(e),
        }
    }
    if errs.is_empty() { Ok(out) } else { Err(errs) }
}

/// One top-level form: `spec`, `law`, `refines`, `assume-total`, `effect-law`, `conforms`, or
/// anything `toplevel_from` accepts.
pub fn form_from(s: &Sexpr, index: usize) -> Result<Form, Diagnostic> {
    if let Sexpr::List(items) = s {
        match items.as_slice() {
            [Sexpr::Symbol(k), rest @ ..] if k == "spec" => return spec_from(rest, index),
            [Sexpr::Symbol(k), rest @ ..] if k == "law" => return law_from(rest, index),
            [Sexpr::Symbol(k), rest @ ..] if k == "effect-law" => {
                return effect_law_from(rest, index);
            }
            [Sexpr::Symbol(k), rest @ ..] if k == "conforms" => return conforms_from(rest, index),
            [Sexpr::Symbol(k), ..] if k == "refines" => {
                return refines_from(s, index).map(Form::Refines);
            }
            [Sexpr::Symbol(k), ..] if k == "assume-total" => {
                return assume_from(s, index).map(Form::AssumeTotal);
            }
            _ => {}
        }
    }
    toplevel_from(s, index).map(Form::Top)
}

fn bad_name(name: &str, what: &str, hint: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "parse.bad_name",
        format!("`{name}` is not a valid {what} name"),
    )
    .at_path(path)
    .hint(hint)
}

const VAR_HINT: &str = "these names may not start with an uppercase letter or be keywords; names with a segment starting with ? are holes";

const EFFECT_HINT: &str = "the effect is an effect name, as in (effect NAME ...)";

fn spec_from(rest: &[Sexpr], index: usize) -> Result<Form, Diagnostic> {
    let shape = "(spec NAME : TYPE (prop PNAME EXPR) | (requires RNAME EXPR) ...)";
    let form_path = AstPath::root(format!("form[{index}]"));
    let [Sexpr::Symbol(name), Sexpr::Symbol(colon), ty, rows @ ..] = rest else {
        return Err(bad_form("spec", shape, &form_path));
    };
    if colon != ":" || rows.is_empty() {
        return Err(bad_form("spec", shape, &form_path));
    }
    if is_keyword(name) {
        return Err(reserved_name(name, &form_path));
    }
    if !is_var_name(name) {
        return Err(bad_name(name, "definition", VAR_HINT, &form_path));
    }
    let path = AstPath::root(name.clone());
    let ty = type_from(ty, &path.ty())?;
    if rows.len() > MAX_WIDTH {
        return Err(too_large(
            format!("`{name}` has {} rows", rows.len()),
            &path,
        ));
    }
    let mut props: Vec<PropDecl> = Vec::new();
    let mut requires: Vec<RequiresDecl> = Vec::new();
    for row in rows {
        // The row's kind, from its head symbol. Each kind keeps its own row index, so a spec of
        // props alone keeps V1's paths and diagnostics.
        let parts: &[Sexpr] = match row {
            Sexpr::List(parts) => parts,
            _ => &[],
        };
        let head = match parts.first() {
            Some(Sexpr::Symbol(k)) => k.as_str(),
            _ => "",
        };
        let (form, rshape, what, rpath) = match head {
            "requires" => (
                "requires",
                "(requires RNAME EXPR)",
                "requires row",
                path.indexed("requires", requires.len()),
            ),
            "prop" => (
                "prop",
                "(prop PNAME EXPR)",
                "property",
                path.indexed("prop", props.len()),
            ),
            _ => {
                return Err(bad_form(
                    "prop",
                    "(prop PNAME EXPR) or (requires RNAME EXPR)",
                    &path.indexed("prop", props.len()),
                ));
            }
        };
        let [_, Sexpr::Symbol(rname), body] = parts else {
            return Err(bad_form(form, rshape, &rpath));
        };
        if is_keyword(rname) {
            return Err(
                reserved(rname, &format!("name a {what}"), &rpath).hint("choose another name")
            );
        }
        if !is_var_name(rname) || rname.contains('/') {
            return Err(bad_name(
                rname,
                what,
                &format!(
                    "{what} names may not contain `/`, start with an uppercase letter or be keywords"
                ),
                &rpath,
            ));
        }
        if props.iter().any(|q| &q.name == rname) || requires.iter().any(|q| &q.name == rname) {
            return Err(Diagnostic::new(
                "resolve.duplicate_prop",
                format!("the spec for `{name}` has two rows named `{rname}`"),
            )
            .at_path(&rpath));
        }
        let body = hole_free_body(body, &AstPath::root(prop_name(name, rname)).body())?;
        let rname = rname.clone();
        if form == "requires" {
            requires.push(RequiresDecl { name: rname, body });
        } else {
            props.push(PropDecl { name: rname, body });
        }
    }
    Ok(Form::Spec(SpecDecl {
        name: name.clone(),
        ty,
        requires,
        props,
    }))
}

/// `(refines NAME F M [via ABS] [when INV])`, given the whole list.
pub fn refines_from(s: &Sexpr, index: usize) -> Result<RefinesDecl, Diagnostic> {
    let shape = "(refines NAME F M [via ABS] [when INV])";
    let form_path = AstPath::root(format!("form[{index}]"));
    let bad = || bad_form("refines", shape, &form_path);
    let Sexpr::List(items) = s else {
        return Err(bad());
    };
    let mut syms = Vec::with_capacity(items.len());
    for i in items {
        let Sexpr::Symbol(x) = i else {
            return Err(bad());
        };
        syms.push(x.as_str());
    }
    let ["refines", name, imp, model, tail @ ..] = syms.as_slice() else {
        return Err(bad());
    };
    let (via, when) = match tail {
        [] => (None, None),
        ["via", a] => (Some(*a), None),
        ["via", a, "when", i] => (Some(*a), Some(*i)),
        ["when", _] => {
            return Err(Diagnostic::new(
                "refines.when_without_via",
                "`when` needs `via`: the invariant applies to the representations `via` maps",
            )
            .at_path(&form_path)
            .hint("add `via ABS` before `when`, or drop `when`"));
        }
        _ => return Err(bad()),
    };
    if is_keyword(name) {
        return Err(reserved(name, "name a law", &form_path).hint("choose another name"));
    }
    if !is_var_name(name) {
        return Err(bad_name(name, "law", VAR_HINT, &form_path));
    }
    for n in [Some(*imp), Some(*model), via, when].into_iter().flatten() {
        if is_keyword(n) {
            return Err(reserved(n, "name a definition", &form_path));
        }
        if !is_var_name(n) {
            return Err(bad_name(n, "definition", VAR_HINT, &form_path));
        }
    }
    Ok(RefinesDecl {
        name: name.to_string(),
        imp: imp.to_string(),
        model: model.to_string(),
        via: via.map(str::to_string),
        when: when.map(str::to_string),
    })
}

/// `(assume-total NAME)`, the whole list. NAME must be a definition name.
pub fn assume_from(s: &Sexpr, index: usize) -> Result<AssumeDecl, Diagnostic> {
    let form_path = AstPath::root(format!("form[{index}]"));
    let bad = || bad_form("assume-total", "(assume-total NAME)", &form_path);
    let Sexpr::List(items) = s else {
        return Err(bad());
    };
    let [Sexpr::Symbol(k), Sexpr::Symbol(name)] = items.as_slice() else {
        return Err(bad());
    };
    if k != "assume-total" {
        return Err(bad());
    }
    if is_keyword(name) {
        return Err(reserved(name, "name a definition", &form_path));
    }
    if !is_var_name(name) {
        return Err(bad_name(name, "definition", VAR_HINT, &form_path));
    }
    Ok(AssumeDecl { name: name.clone() })
}

fn law_from(rest: &[Sexpr], index: usize) -> Result<Form, Diagnostic> {
    let form_path = AstPath::root(format!("form[{index}]"));
    let [Sexpr::Symbol(name), body] = rest else {
        return Err(bad_form("law", "(law NAME EXPR)", &form_path));
    };
    if is_keyword(name) {
        return Err(reserved(name, "name a law", &form_path).hint("choose another name"));
    }
    if !is_var_name(name) {
        return Err(bad_name(name, "law", VAR_HINT, &form_path));
    }
    let body = hole_free_body(body, &AstPath::root(name.clone()).body())?;
    Ok(Form::Law(LawDecl {
        name: name.clone(),
        body,
    }))
}

/// Parses exactly one expression (used by `eval`/`typeof`); paths are rooted at `expr`.
pub fn parse_expr(src: &str) -> Result<Expr, Diagnostic> {
    let forms = read_one(src)?;
    match forms.as_slice() {
        [e] => expr_from(e, &AstPath::root("expr")),
        _ => Err(Diagnostic::new(
            "parse.expected_one_expr",
            format!("expected exactly one expression, found {}", forms.len()),
        )),
    }
}

pub fn parse_type(src: &str) -> Result<Type, Diagnostic> {
    let forms = read_one(src)?;
    match forms.as_slice() {
        [t] => type_from(t, &AstPath::root("type")),
        _ => Err(Diagnostic::new(
            "parse.expected_one_type",
            format!("expected exactly one type, found {}", forms.len()),
        )),
    }
}

pub fn toplevel_from(s: &Sexpr, index: usize) -> Result<TopLevel, Diagnostic> {
    let form_path = AstPath::root(format!("form[{index}]"));
    let bad_top = || {
        Diagnostic::new("parse.bad_toplevel", "expected a top-level form")
            .at_path(&form_path)
            .expected("(def NAME [: TYPE] EXPR), (data HEAD CTOR ...) or (effect HEAD OP ...)")
            .actual(s.to_string())
    };
    let Sexpr::List(items) = s else {
        return Err(bad_top());
    };
    match items.as_slice() {
        [Sexpr::Symbol(k), Sexpr::Symbol(name), rest @ ..] if k == "def" => {
            if is_keyword(name) {
                return Err(reserved_name(name, &form_path));
            }
            if !is_var_name(name) {
                return Err(Diagnostic::new(
                    "parse.bad_name",
                    format!("`{name}` is not a valid definition name"),
                )
                .at_path(&form_path)
                .hint("definition names may not start with an uppercase letter or be keywords; names with a segment starting with ? are holes"));
            }
            let path = AstPath::root(name.clone());
            match rest {
                [body] if !matches!(body, Sexpr::Symbol(s) if s == ":") => {
                    Ok(TopLevel::Def(DefDecl {
                        name: name.clone(),
                        ann: None,
                        body: expr_from(body, &path.body())?,
                    }))
                }
                [Sexpr::Symbol(colon), ty, body] if colon == ":" => Ok(TopLevel::Def(DefDecl {
                    name: name.clone(),
                    ann: Some(type_from(ty, &path.ty())?),
                    body: expr_from(body, &path.body())?,
                })),
                _ => Err(bad_form("def", "(def NAME [: TYPE] EXPR)", &path)),
            }
        }
        [Sexpr::Symbol(k), head, ctors @ ..] if k == "data" => data_from(head, ctors, &form_path),
        [Sexpr::Symbol(k), head, ops @ ..] if k == "effect" => effect_from(head, ops, &form_path),
        _ => Err(bad_top()),
    }
}

#[inline(never)]
fn reserved_name(name: &str, path: &AstPath) -> Diagnostic {
    reserved(name, "name a definition", path).hint("choose another name")
}

/// The head of a `data` or `effect` form: `NAME` or `(NAME a ...)`.
fn decl_head(
    head: &Sexpr,
    form: &str,
    shape: &str,
    form_path: &AstPath,
) -> Result<(Name, Vec<Name>), Diagnostic> {
    if let Sexpr::Symbol(n) = head {
        hole_name(n, form, form_path)?;
    }
    if let Sexpr::List(items) = head
        && let Some(Sexpr::Symbol(n)) = items.first()
    {
        hole_name(n, form, form_path)?;
    }
    match head {
        Sexpr::Symbol(n) if is_ctor_name(n) => Ok((n.clone(), vec![])),
        Sexpr::List(items) => match items.as_slice() {
            [Sexpr::Symbol(n), ps @ ..] if is_ctor_name(n) && !ps.is_empty() => {
                let mut params = Vec::new();
                for (i, p) in ps.iter().enumerate() {
                    match p {
                        Sexpr::Symbol(v) if is_type_var(v) => params.push(v.clone()),
                        _ => {
                            return Err(bad_type_var(p, &AstPath::root(n.clone()).param(i)));
                        }
                    }
                }
                Ok((n.clone(), params))
            }
            _ => Err(bad_form(form, shape, form_path)),
        },
        _ => Err(bad_form(form, shape, form_path)),
    }
}

/// `(effect NAME OP ... LAW ...)` or `(effect (NAME p ...) OP ... LAW ...)`, each `OP` being
/// `(op : (-> ARG ... RESULT))` and each `LAW` `(law NAME (fn (x ...) BOOL))`.
fn effect_from(head: &Sexpr, ops: &[Sexpr], form_path: &AstPath) -> Result<TopLevel, Diagnostic> {
    let shape = "(effect NAME OP ... LAW ...) or (effect (NAME a ...) OP ... LAW ...)";
    let lower = match head {
        Sexpr::List(items) => items.first(),
        h => Some(h),
    };
    if let Some(Sexpr::Symbol(n)) = lower
        && !is_ctor_name(n)
    {
        return Err(bad_name(
            n,
            "effect",
            "effect names start with an uppercase letter, as data type names do",
            form_path,
        ));
    }
    let (name, params) = decl_head(head, "effect", shape, form_path)?;
    let path = AstPath::root(name.clone());
    if ops.len() > MAX_WIDTH {
        return Err(too_large(
            format!("`{name}` has {} operations and laws", ops.len()),
            &path,
        ));
    }
    let op_shape = "(OP : (-> ARG ... RESULT))";
    let mut out = Vec::new();
    let mut laws: Vec<LawDecl> = Vec::new();
    for o in ops {
        // A law row: `(law NAME BODY)`. An operation may still be called `law`: its second
        // element is `:`.
        if let Sexpr::List(parts) = o
            && let [Sexpr::Symbol(k), rest @ ..] = parts.as_slice()
            && k == "law"
            && !matches!(rest.first(), Some(Sexpr::Symbol(c)) if c == ":")
        {
            let lpath = path.law(laws.len());
            laws.push(effect_law_row(&name, parts, &laws, &lpath)?);
            continue;
        }
        let opath = path.op(out.len());
        if !laws.is_empty() {
            return Err(bad_form("effect", "(effect NAME OP ... LAW ...)", &opath)
                .hint("an effect's laws come after its operations"));
        }
        let bad = || {
            bad_form("effect", op_shape, &opath)
                .hint("operations are monomorphic beyond the effect's parameters")
        };
        let Sexpr::List(parts) = o else {
            return Err(bad());
        };
        let [Sexpr::Symbol(op), Sexpr::Symbol(colon), sig] = parts.as_slice() else {
            return Err(bad());
        };
        if colon != ":" {
            return Err(bad());
        }
        if op == "return" {
            return Err(bad_name(
                op,
                "operation",
                "`return` names a handler's return clause; choose another name",
                &opath,
            ));
        }
        if is_keyword(op) {
            return Err(reserved(op, "name an operation", &opath).hint("choose another name"));
        }
        if !is_var_name(op) {
            return Err(bad_name(op, "operation", VAR_HINT, &opath));
        }
        let sig = type_from(sig, &opath.sig())?;
        if !matches!(sig, Type::Fun(..)) {
            return Err(bad());
        }
        out.push(OpDecl {
            name: op.clone(),
            sig,
        });
    }
    Ok(TopLevel::Effect(EffectDecl {
        name,
        params,
        ops: out,
        laws,
    }))
}

/// Checks the name of an effect's law: its row is named `EFFECT/LAW`, so no `/`.
fn check_law_name(lname: &str, path: &AstPath) -> Result<(), Diagnostic> {
    if is_keyword(lname) {
        return Err(reserved(lname, "name a law", path).hint("choose another name"));
    }
    if !is_var_name(lname) || lname.contains('/') {
        return Err(bad_name(
            lname,
            "law",
            "law names may not contain `/`, start with an uppercase letter or be keywords",
            path,
        ));
    }
    Ok(())
}

/// One `(law NAME BODY)` row of the effect `effect`, given its parts; `laws` are the rows before.
fn effect_law_row(
    effect: &str,
    parts: &[Sexpr],
    laws: &[LawDecl],
    lpath: &AstPath,
) -> Result<LawDecl, Diagnostic> {
    let [_, Sexpr::Symbol(lname), body] = parts else {
        return Err(bad_form("effect", "(law NAME (fn (x ...) BOOL))", lpath));
    };
    check_law_name(lname, lpath)?;
    if laws.iter().any(|l| &l.name == lname) {
        return Err(Diagnostic::new(
            "resolve.duplicate_prop",
            format!("the effect `{effect}` has two laws named `{lname}`"),
        )
        .at_path(lpath)
        .hint("give each law its own name"));
    }
    let body = expr_from(body, &AstPath::root(prop_name(effect, lname)).body())?;
    Ok(LawDecl {
        name: lname.clone(),
        body,
    })
}

/// `(effect-law EFFECT NAME EXPR)`: one stored law of an effect.
fn effect_law_from(rest: &[Sexpr], index: usize) -> Result<Form, Diagnostic> {
    let form_path = AstPath::root(format!("form[{index}]"));
    let [Sexpr::Symbol(effect), Sexpr::Symbol(lname), body] = rest else {
        return Err(bad_form(
            "effect-law",
            "(effect-law EFFECT NAME EXPR)",
            &form_path,
        ));
    };
    if !is_ctor_name(effect) {
        return Err(bad_name(effect, "effect", EFFECT_HINT, &form_path));
    }
    check_law_name(lname, &form_path)?;
    let body = expr_from(body, &AstPath::root(prop_name(effect, lname)).body())?;
    Ok(Form::EffectLaw(EffectLawDecl {
        effect: effect.clone(),
        law: LawDecl {
            name: lname.clone(),
            body,
        },
    }))
}

/// `(conforms HANDLER EFFECT [LAW])`.
fn conforms_from(rest: &[Sexpr], index: usize) -> Result<Form, Diagnostic> {
    let form_path = AstPath::root(format!("form[{index}]"));
    let bad = || bad_form("conforms", "(conforms HANDLER EFFECT [LAW])", &form_path);
    let (handler, effect, law) = match rest {
        [Sexpr::Symbol(h), Sexpr::Symbol(e)] => (h, e, None),
        [Sexpr::Symbol(h), Sexpr::Symbol(e), Sexpr::Symbol(l)] => (h, e, Some(l)),
        _ => return Err(bad()),
    };
    if is_keyword(handler) {
        return Err(reserved(handler, "name a handler", &form_path));
    }
    if !is_var_name(handler) {
        return Err(bad_name(
            handler,
            "handler",
            "the handler is a definition name",
            &form_path,
        ));
    }
    if !is_ctor_name(effect) {
        return Err(bad_name(effect, "effect", EFFECT_HINT, &form_path));
    }
    if let Some(l) = law {
        check_law_name(l, &form_path)?;
    }
    Ok(Form::Conforms(ConformsDecl {
        handler: handler.clone(),
        effect: effect.clone(),
        law: law.cloned(),
    }))
}

fn data_from(head: &Sexpr, ctors: &[Sexpr], form_path: &AstPath) -> Result<TopLevel, Diagnostic> {
    let shape = "(data NAME CTOR ...) or (data (NAME a ...) CTOR ...)";
    let (name, params) = decl_head(head, "data", shape, form_path)?;
    let path = AstPath::root(name.clone());
    if ctors.len() > MAX_WIDTH {
        return Err(too_large(
            format!("`{name}` has {} constructors", ctors.len()),
            &path,
        ));
    }
    const OPTIONS: [&str; 3] = ["opaque", "generate-via", "canonical-via"];
    let option_hint = "a data type's options are (opaque), (generate-via f) and (canonical-via g), each at most once, before its constructors";
    let bad_option = |seg: &str, msg: String, actual: &Sexpr| {
        Diagnostic::new("parse.bad_data_option", msg)
            .at_path(&path.child(seg))
            .actual(actual.to_string())
            .hint(option_hint)
    };
    let mut options = DataOptions::default();
    let mut seen: Vec<String> = Vec::new();
    let mut rest = ctors;
    while let [Sexpr::List(parts), tail @ ..] = rest {
        let [Sexpr::Symbol(k), args @ ..] = parts.as_slice() else {
            break;
        };
        if is_ctor_name(k) {
            break;
        }
        if seen.contains(k) {
            return Err(bad_option(k, format!("`({k})` is given twice"), &rest[0]));
        }
        match (k.as_str(), args) {
            ("opaque", []) => options.opaque = true,
            ("generate-via" | "canonical-via", [Sexpr::Symbol(f)]) if is_var_name(f) => {
                let slot = if k == "generate-via" {
                    &mut options.generate_via
                } else {
                    &mut options.canonical_via
                };
                *slot = Some(f.clone());
            }
            (k, _) if OPTIONS.contains(&k) => {
                let takes = if k == "opaque" {
                    "nothing"
                } else {
                    "one definition name"
                };
                return Err(bad_option(k, format!("`{k}` takes {takes}"), &rest[0]));
            }
            (k, _) => {
                return Err(bad_option(
                    k,
                    format!("`{k}` is not a data option"),
                    &rest[0],
                ));
            }
        }
        seen.push(k.clone());
        rest = tail;
    }
    let mut out = Vec::new();
    for (i, c) in rest.iter().enumerate() {
        let cpath = path.ctor(i);
        let bad_ctor = || {
            Diagnostic::new("parse.bad_ctor", "expected a constructor declaration")
                .at_path(&cpath)
                .expected("(Ctor FIELD ...) or (Ctor : TYPE)")
                .actual(c.to_string())
        };
        let Sexpr::List(parts) = c else {
            return Err(bad_ctor());
        };
        if let Some(Sexpr::Symbol(cn)) = parts.first() {
            hole_name(cn, "constructor", &cpath)?;
        }
        match parts.as_slice() {
            [Sexpr::Symbol(k), ..] if OPTIONS.contains(&k.as_str()) => {
                return Err(bad_option(
                    k,
                    format!("`({k})` must come before the constructors"),
                    c,
                ));
            }
            [Sexpr::Symbol(cn), Sexpr::Symbol(colon), sig] if is_ctor_name(cn) && colon == ":" => {
                out.push(CtorDecl::Gadt {
                    name: cn.clone(),
                    sig: type_from(sig, &cpath.sig())?,
                });
            }
            [Sexpr::Symbol(cn), Sexpr::Symbol(colon), ..] if is_ctor_name(cn) && colon == ":" => {
                return Err(bad_ctor());
            }
            [Sexpr::Symbol(cn), fields @ ..] if is_ctor_name(cn) => {
                let fields = fields
                    .iter()
                    .enumerate()
                    .map(|(j, f)| type_from(f, &cpath.field(j)))
                    .collect::<Result<Vec<_>, _>>()?;
                out.push(CtorDecl::Plain {
                    name: cn.clone(),
                    fields,
                });
            }
            _ => return Err(bad_ctor()),
        }
    }
    Ok(TopLevel::Data(DataDecl {
        name,
        params,
        options,
        ctors: out,
    }))
}

/// `(->> x s1 ... sn)` (Y1): thread `x` through as each step's last argument. A list step
/// `(h a ...)` becomes `(h a ... acc)`, any other step `f` becomes `(f acc)`. Paths, depths
/// and errors are those of the expansion as written, but the expansion is never built: `x`
/// is converted once, in place, at the innermost call's hole, so a `->>` nested in another
/// `->>`'s input costs nothing extra.
fn thread_from(rest: &[Sexpr], path: &AstPath, d: usize) -> Result<Expr, Diagnostic> {
    let open = thread_open(rest, path, d)?;
    let x = expr_at(open.x, &open.path, open.depth)?;
    thread_close(open.calls, x)
}

/// One call of a `->>`'s expansion.
struct ThreadCall<'a> {
    /// The step's head: a constructor's name, or the function with the call's path and the
    /// head's depth.
    head: ThreadHead<'a>,
    /// The arguments before the hole the previous call (or `x`) fills, converted.
    args: Vec<Expr>,
}

enum ThreadHead<'a> {
    Ctor(&'a str),
    Fn(&'a Sexpr, AstPath, usize),
}

/// A `->>` with its steps converted up to the innermost hole, where `x` goes.
struct ThreadOpen<'a> {
    x: &'a Sexpr,
    path: AstPath,
    depth: usize,
    /// Outermost (the last step) first.
    calls: Vec<ThreadCall<'a>>,
}

/// Validates `(->> x s1 ... sn)`, then converts each call's leading arguments from the
/// outermost in, as `app_from` and `ctor_from` would convert the expansion: a call's
/// arguments come before its hole, and a function head after it (in `thread_close`). Out of
/// line so `thread_from`, which sits on the `expr_at` recursion path, keeps a small frame.
#[inline(never)]
fn thread_open<'a>(
    rest: &'a [Sexpr],
    path: &AstPath,
    d: usize,
) -> Result<ThreadOpen<'a>, Diagnostic> {
    let Some((x, steps)) = rest.split_first() else {
        return Err(bad_form("->>", "(->> EXPR STEP ...)", path));
    };
    if steps.len() > MAX_WIDTH {
        return Err(too_large(
            format!("this `->>` has {} steps", steps.len()),
            path,
        ));
    }
    for (i, s) in steps.iter().enumerate() {
        if let Some(what) = step_problem(s) {
            return Err(bad_step(i, &what, path));
        }
    }
    let mut calls = Vec::with_capacity(steps.len());
    let mut path = path.clone();
    let mut d = d;
    for s in steps.iter().rev() {
        // `expr_at`'s check on the call node itself.
        if d > MAX_DEPTH {
            return Err(too_deep(&path));
        }
        let (head, lead) = match s {
            Sexpr::List(items) => (&items[0], &items[1..]),
            f => (f, &[][..]),
        };
        // `(C a ... acc)` is `ctor_from`: every argument one level down. `(h a ... acc)` is
        // `app_from` over n = lead + 1 arguments: argument i at n - i, the head at n.
        let n = lead.len() + 1;
        let ctor = match head {
            Sexpr::Symbol(h) if is_ctor_name(h) => Some(h.as_str()),
            _ => None,
        };
        let mut args = Vec::with_capacity(n);
        for (i, a) in lead.iter().enumerate() {
            let ad = if ctor.is_some() { d + 1 } else { d + n - i };
            args.push(expr_at(a, &path.arg(i), ad)?);
        }
        // The hole is the last argument: one level down either way.
        let hole = path.arg(lead.len());
        let call = std::mem::replace(&mut path, hole);
        let head = match ctor {
            Some(c) => ThreadHead::Ctor(c),
            None => ThreadHead::Fn(head, call, d + n),
        };
        calls.push(ThreadCall { head, args });
        d += 1;
    }
    Ok(ThreadOpen {
        x,
        path,
        depth: d,
        calls,
    })
}

/// Wraps the converted `x` in the calls `thread_open` started, innermost first, converting
/// each function head after its arguments as `app_from` does.
#[inline(never)]
fn thread_close(calls: Vec<ThreadCall<'_>>, x: Expr) -> Result<Expr, Diagnostic> {
    let mut acc = x;
    for ThreadCall { head, mut args } in calls.into_iter().rev() {
        args.push(acc);
        acc = match head {
            ThreadHead::Ctor(c) => Expr::Ctor(c.to_string(), args),
            ThreadHead::Fn(h, call, hd) => Expr::App(bx(expr_at(h, &call.head(), hd)?), args),
        };
    }
    Ok(acc)
}

/// Why `s` cannot be a `->>` step, if it cannot.
#[inline(never)]
fn step_problem(s: &Sexpr) -> Option<String> {
    match s {
        Sexpr::Symbol(h) if is_keyword(h) || h == "_" => Some(format!("is the keyword `{h}`")),
        Sexpr::List(items) => match items.first() {
            None => Some("is ()".to_string()),
            Some(Sexpr::Symbol(h)) if is_keyword(h) || h == "_" => Some(format!("is a `{h}` form")),
            Some(_) => None,
        },
        _ => None,
    }
}

#[inline(never)]
fn bad_step(i: usize, what: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new(
        "parse.bad_form",
        format!("malformed `->>`: step {} {what}", i + 1),
    )
    .at_path(path)
    .expected("(->> EXPR STEP ...)")
    .hint(
        "a step is a function or a call missing its last argument; to use a lambda, call \
         it: ((fn (y) …))",
    )
}
