//! `Sexpr` → surface AST. Every error carries the AST path of the offending node.

use crate::ast::*;
use crate::diag::Diagnostic;
use crate::path::AstPath;
use crate::sexpr::Sexpr;

/// Reserved words: never usable as variable names.
pub const KEYWORDS: &[&str] = &[
    "fn", "let", "if", "match", "the", "quote", "splice", "data", "def", "forall", "->", ":", "_",
    "true", "false", "unit",
];

/// `Int` is 63-bit because of the tagged value representation.
pub const INT_MIN: i64 = -(1 << 62);
pub const INT_MAX: i64 = (1 << 62) - 1;

pub fn is_ctor_name(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_uppercase())
}

pub fn is_var_name(s: &str) -> bool {
    !is_ctor_name(s) && !KEYWORDS.contains(&s)
}

fn is_type_var(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_lowercase()) && !KEYWORDS.contains(&s)
}

fn bad_form(form: &str, shape: &str, path: &AstPath) -> Diagnostic {
    Diagnostic::new("parse.bad_form", format!("malformed `{form}`"))
        .at_path(path)
        .expected(shape)
}

fn bad_type_var(v: &Sexpr, path: &AstPath) -> Diagnostic {
    Diagnostic::new("parse.bad_type_var", "expected a lowercase type variable")
        .at_path(path)
        .actual(v.to_string())
}

pub fn type_from(s: &Sexpr, path: &AstPath) -> Result<Type, Diagnostic> {
    let bad = || {
        Diagnostic::new("parse.bad_type", "not a valid type")
            .at_path(path)
            .actual(s.to_string())
    };
    match s {
        Sexpr::Symbol(n) if is_ctor_name(n) => Ok(Type::Con(n.clone(), vec![])),
        Sexpr::Symbol(n) if is_type_var(n) => Ok(Type::Var(n.clone())),
        Sexpr::List(items) => match items.as_slice() {
            [Sexpr::Symbol(h), rest @ ..] if h == "->" => {
                let Some((res, args)) = rest.split_last() else {
                    return Err(bad_form("->", "(-> ARG ... RESULT)", path));
                };
                let args = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| type_from(a, &path.indexed("arg", i)))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Type::Fun(
                    args,
                    Box::new(type_from(res, &path.child("result"))?),
                ))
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
                        _ => return Err(bad_type_var(v, &path.indexed("var", i))),
                    }
                }
                Ok(Type::Forall(
                    names,
                    Box::new(type_from(body, &path.child("body"))?),
                ))
            }
            [Sexpr::Symbol(h), args @ ..] if is_ctor_name(h) && !args.is_empty() => {
                let args = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| type_from(a, &path.indexed("arg", i)))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Type::Con(h.clone(), args))
            }
            _ => Err(bad()),
        },
        _ => Err(bad()),
    }
}
