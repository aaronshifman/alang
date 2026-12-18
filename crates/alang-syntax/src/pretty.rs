//! The canonical pretty-printer (PP1): a form's text laid out to fit [`WIDTH`] columns.
//!
//! A Wadler/Leijen-style document is built from the form's `to_sexpr()` and rendered greedily:
//! a group prints flat iff it fits in the rest of the current line (counting whatever follows it
//! up to the next line break, such as closing parens), else every line break in it breaks. Flat
//! text is exactly `to_sexpr().to_string()`: atoms come from `Sexpr`'s `Display` and every
//! separator prints as one space when flat. Only whitespace differs, so the text reads back to the
//! same form. Rules are keyed on the head symbol: the top-level form kinds at the root, the
//! expression keywords (`fn`, `let`, `letrec`, `do`, `if`, `match`, `handle`) below it. Keywords
//! can't be names, so a type, pattern or application never takes a keyword rule.

use crate::ast::Form;
use crate::sexpr::Sexpr;

/// The canonical line width.
pub const WIDTH: usize = 80;

/// Indent of a broken group's children, relative to its opening paren.
const INDENT: usize = 2;

enum Doc {
    Text(String),
    /// A space when its group is flat, else a newline and the current indent.
    Line,
    /// Adds to the indent.
    Nest(usize, Box<Doc>),
    /// Sets the indent to the current column.
    Align(Box<Doc>),
    Group(Box<Doc>),
    Concat(Vec<Doc>),
}

fn text(s: impl Into<String>) -> Doc {
    Doc::Text(s.into())
}

fn nest(d: Doc) -> Doc {
    Doc::Nest(INDENT, Box::new(d))
}

fn align(d: Doc) -> Doc {
    Doc::Align(Box::new(d))
}

fn group(d: Doc) -> Doc {
    Doc::Group(Box::new(d))
}

/// A node with its own opening paren: aligned at that paren, breaking as one group.
fn node(parts: Vec<Doc>) -> Doc {
    align(group(Doc::Concat(parts)))
}

/// Each of `items` on its own line at +2 when broken.
fn lines_after<'a>(items: impl IntoIterator<Item = &'a Sexpr>) -> Doc {
    nest(Doc::Concat(
        items
            .into_iter()
            .flat_map(|s| [Doc::Line, doc(s)])
            .collect(),
    ))
}

/// The form `form` laid out for `width` columns. With unlimited width it is exactly
/// `form.to_sexpr().to_string()`.
pub fn pretty_form(form: &Form, width: usize) -> String {
    render(&root(&form.to_sexpr()), width)
}

fn head(items: &[Sexpr]) -> Option<&str> {
    match items.first() {
        Some(Sexpr::Symbol(s)) => Some(s),
        _ => None,
    }
}

fn is_colon(s: &Sexpr) -> bool {
    matches!(s, Sexpr::Symbol(c) if c == ":")
}

/// A top-level form: `def`, `spec`, `data` and `effect` have their own layouts.
fn root(s: &Sexpr) -> Doc {
    let Sexpr::List(items) = s else {
        return doc(s);
    };
    match (head(items), items.as_slice()) {
        (Some("def"), [_, name, colon, ty, body]) if is_colon(colon) => {
            signed(&items[0], name, ty, [body])
        }
        (Some("def" | "law"), [_, _, _]) => keyword_form(items),
        (Some("spec"), [_, name, colon, ty, rows @ ..]) if is_colon(colon) => {
            signed(&items[0], name, ty, rows)
        }
        (Some("data"), [_, decl_head, rest @ ..]) => {
            let n_opts = rest.iter().take_while(|r| is_data_option(r)).count();
            // The header and options stay one unbroken line.
            let mut header = format!("(data {decl_head}");
            for o in &rest[..n_opts] {
                header.push_str(&format!(" {o}"));
            }
            let mut parts = vec![text(header)];
            parts.push(nest(Doc::Concat(
                rest[n_opts..]
                    .iter()
                    .flat_map(|c| [Doc::Line, sig_row(c)])
                    .collect(),
            )));
            parts.push(text(")"));
            node(parts)
        }
        (Some("effect"), [_, _, rows @ ..]) => {
            let parts = vec![
                text("(effect "),
                doc(&items[1]),
                nest(Doc::Concat(
                    rows.iter().flat_map(|r| [Doc::Line, sig_row(r)]).collect(),
                )),
                text(")"),
            ];
            node(parts)
        }
        _ => doc(s),
    }
}

fn is_data_option(s: &Sexpr) -> bool {
    matches!(s, Sexpr::List(items)
        if matches!(head(items), Some("opaque" | "generate-via" | "canonical-via")))
}

/// `(HEAD NAME : TYPE ROW…)`: the header on the first line (TYPE breaking by its own rules if
/// it doesn't fit), then each row at +2.
fn signed<'a>(
    kw: &Sexpr,
    name: &Sexpr,
    ty: &Sexpr,
    rows: impl IntoIterator<Item = &'a Sexpr>,
) -> Doc {
    node(vec![
        text(format!("({kw} {name} : ")),
        doc(ty),
        lines_after(rows),
        text(")"),
    ])
}

/// `(NAME : TYPE)`, a GADT constructor or an effect op: TYPE breaks by its own rules. Anything
/// else by the generic rule.
fn sig_row(s: &Sexpr) -> Doc {
    match s {
        Sexpr::List(items) if items.len() == 3 && is_colon(&items[1]) => node(vec![
            text(format!("({} : ", items[0])),
            doc(&items[2]),
            text(")"),
        ]),
        _ => doc(s),
    }
}

/// Any node below the root.
fn doc(s: &Sexpr) -> Doc {
    let (open, items, close) = match s {
        Sexpr::List(items) => ("(", items, ")"),
        Sexpr::Bracket(items) => ("[", items, "]"),
        atom => return text(atom.to_string()),
    };
    if open == "(" {
        match (head(items), items.as_slice()) {
            (Some("fn" | "if" | "match" | "handle"), [_, _, ..]) => return keyword_form(items),
            (Some("do"), [_, stmts @ ..]) => {
                return node(vec![text("(do"), lines_after(stmts), text(")")]);
            }
            (Some(kw @ ("let" | "letrec")), [_, Sexpr::List(binds), body]) => {
                return let_form(kw, binds, body);
            }
            _ => {}
        }
    }
    let mut kids: Vec<Doc> = items.iter().map(doc).collect();
    // An effect row's `| TAIL` is one unit: the `|` never sits alone on a line.
    if let [.., Sexpr::Symbol(bar), tail] = items.as_slice()
        && open == "["
        && bar == "|"
    {
        kids.truncate(kids.len() - 2);
        kids.push(text(format!("| {tail}")));
    }
    generic(open, kids, close)
}

/// `(KW FIRST REST…)`: FIRST stays on the keyword's line, each of REST on its own line at +2.
fn keyword_form(items: &[Sexpr]) -> Doc {
    node(vec![
        text(format!("({} ", items[0])),
        doc(&items[1]),
        lines_after(&items[2..]),
        text(")"),
    ])
}

/// `(let (B…) BODY)`: the bindings one group, aligned under the first; BODY at +2.
fn let_form(kw: &str, binds: &[Sexpr], body: &Sexpr) -> Doc {
    let mut list = Vec::new();
    for (i, b) in binds.iter().enumerate() {
        if i > 0 {
            list.push(Doc::Line);
        }
        list.push(match b {
            // A letrec binding with a type: `(f : T` then the value at +2.
            Sexpr::List(parts) if parts.len() == 4 && is_colon(&parts[1]) => {
                signed_binding(&parts[0], &parts[2], &parts[3])
            }
            _ => doc(b),
        });
    }
    node(vec![
        text(format!("({kw} (")),
        align(group(Doc::Concat(list))),
        text(")"),
        lines_after([body]),
        text(")"),
    ])
}

fn signed_binding(name: &Sexpr, ty: &Sexpr, value: &Sexpr) -> Doc {
    node(vec![
        text(format!("({name} : ")),
        doc(ty),
        lines_after([value]),
        text(")"),
    ])
}

/// Applications, constructors, types, patterns, effect rows and the remaining forms: HEAD and
/// the first argument on the first line (unless together they don't fit flat, when the first
/// argument also moves down), then each remaining argument on its own line at +2.
fn generic(open: &str, items: Vec<Doc>, close: &str) -> Doc {
    let mut items = items.into_iter();
    match (items.next(), items.next()) {
        (None, _) => text(format!("{open}{close}")),
        (Some(only), None) => Doc::Concat(vec![text(open), only, text(close)]),
        (Some(h), Some(first)) => node(vec![
            text(open),
            h,
            group(nest(Doc::Concat(vec![Doc::Line, first]))),
            nest(Doc::Concat(items.flat_map(|d| [Doc::Line, d]).collect())),
            text(close),
        ]),
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Flat,
    Break,
}

/// Greedy rendering: a group is flat iff it fits in what is left of the line.
fn render(d: &Doc, width: usize) -> String {
    let mut out = String::new();
    let mut col = 0usize;
    let mut stack: Vec<(usize, Mode, &Doc)> = vec![(0, Mode::Break, d)];
    while let Some((ind, mode, d)) = stack.pop() {
        match d {
            Doc::Text(s) => {
                out.push_str(s);
                col += s.chars().count();
            }
            Doc::Line => match mode {
                Mode::Flat => {
                    out.push(' ');
                    col += 1;
                }
                Mode::Break => {
                    out.push('\n');
                    out.extend(std::iter::repeat_n(' ', ind));
                    col = ind;
                }
            },
            Doc::Nest(i, inner) => stack.push((ind + i, mode, inner)),
            Doc::Align(inner) => stack.push((col, mode, inner)),
            Doc::Concat(parts) => stack.extend(parts.iter().rev().map(|p| (ind, mode, p))),
            Doc::Group(inner) => {
                let m = if mode == Mode::Flat || fits(width.saturating_sub(col), inner, &stack) {
                    Mode::Flat
                } else {
                    Mode::Break
                };
                stack.push((ind, m, inner));
            }
        }
    }
    out
}

/// Whether `d` flat, followed by `rest` up to its next line break, fits in `room` columns.
fn fits(room: usize, d: &Doc, rest: &[(usize, Mode, &Doc)]) -> bool {
    let mut room = room;
    let mut local: Vec<(Mode, &Doc)> = vec![(Mode::Flat, d)];
    let mut next = rest.len();
    loop {
        let (mode, d) = match local.pop() {
            Some(x) => x,
            None if next > 0 => {
                next -= 1;
                (rest[next].1, rest[next].2)
            }
            None => return true,
        };
        match d {
            Doc::Text(s) => match room.checked_sub(s.chars().count()) {
                Some(r) => room = r,
                None => return false,
            },
            Doc::Line => match mode {
                Mode::Flat => match room.checked_sub(1) {
                    Some(r) => room = r,
                    None => return false,
                },
                Mode::Break => return true,
            },
            Doc::Nest(_, inner) | Doc::Align(inner) | Doc::Group(inner) => {
                local.push((mode, inner))
            }
            Doc::Concat(parts) => local.extend(parts.iter().rev().map(|p| (mode, p))),
        }
    }
}
