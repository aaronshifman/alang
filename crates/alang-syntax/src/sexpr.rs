//! The S-expression data type and its canonical printer.

use crate::reader::is_valid_symbol;
use std::fmt;
use std::fmt::Write as _;

#[derive(Debug, Clone, PartialEq)]
pub enum Sexpr {
    Symbol(String),
    Int(i64),
    Float(f64),
    Str(String),
    Char(char),
    /// `#x"00ff"`: a Bytes literal.
    Bytes(Vec<u8>),
    List(Vec<Sexpr>),
    /// `[a b c]`: only meaningful as an effect row inside a type's `(! ROW T)`.
    Bracket(Vec<Sexpr>),
}

/// Characters written with a multi-letter name: `#\space`.
pub(crate) const CHAR_NAMES: &[(&str, char)] = &[
    ("space", ' '),
    ("newline", '\n'),
    ("tab", '\t'),
    ("return", '\r'),
];

impl Sexpr {
    pub fn sym(s: &str) -> Sexpr {
        Sexpr::Symbol(s.to_string())
    }
}

/// Shortest round-tripping decimal form, always containing a `.` so the reader sees a float;
/// `#nan`, `#inf` and `#-inf` for the non-finite values (every NaN prints as `#nan`).
pub fn format_float(x: f64) -> String {
    if x.is_nan() {
        return "#nan".into();
    }
    if x.is_infinite() {
        return if x > 0.0 { "#inf" } else { "#-inf" }.into();
    }
    let s = format!("{x:?}");
    if s.contains('.') {
        s
    } else if let Some(i) = s.find('e') {
        format!("{}.0{}", &s[..i], &s[i..])
    } else {
        format!("{s}.0")
    }
}

impl fmt::Display for Sexpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Sexpr::Symbol(s) => {
                debug_assert!(is_valid_symbol(s), "symbol {s:?} cannot be read back");
                f.write_str(s)
            }
            Sexpr::Int(n) => write!(f, "{n}"),
            Sexpr::Float(x) => f.write_str(&format_float(*x)),
            Sexpr::Str(s) => {
                f.write_str("\"")?;
                for c in s.chars() {
                    match c {
                        '"' => f.write_str("\\\"")?,
                        '\\' => f.write_str("\\\\")?,
                        '\n' => f.write_str("\\n")?,
                        '\t' => f.write_str("\\t")?,
                        '\r' => f.write_str("\\r")?,
                        c => write!(f, "{c}")?,
                    }
                }
                f.write_str("\"")
            }
            Sexpr::Char(c) => match CHAR_NAMES.iter().find(|(_, ch)| ch == c) {
                Some((name, _)) => write!(f, "#\\{name}"),
                None => write!(f, "#\\{c}"),
            },
            Sexpr::Bytes(b) => f.write_str(&bytes_text(b)),
            Sexpr::List(items) => write_seq(f, "(", items, ")"),
            Sexpr::Bracket(items) => write_seq(f, "[", items, "]"),
        }
    }
}

fn write_seq(f: &mut fmt::Formatter<'_>, open: &str, items: &[Sexpr], close: &str) -> fmt::Result {
    f.write_str(open)?;
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            f.write_str(" ")?;
        }
        write!(f, "{item}")?;
    }
    f.write_str(close)
}

/// The canonical Bytes literal: `#x"…"`, two lowercase hex digits per byte.
pub fn bytes_text(bs: &[u8]) -> String {
    let mut s = String::with_capacity(4 + 2 * bs.len());
    s.push_str("#x\"");
    for b in bs {
        let _ = write!(s, "{b:02x}");
    }
    s.push('"');
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bytes_print_as_lowercase_hex_literals() {
        assert_eq!(bytes_text(&[]), "#x\"\"");
        assert_eq!(bytes_text(&[0, 0xAB, 0x10]), "#x\"00ab10\"");
    }

    #[test]
    fn prints_canonically() {
        let e = Sexpr::List(vec![
            Sexpr::sym("def"),
            Sexpr::Int(-3),
            Sexpr::Float(1e100),
            Sexpr::Float(2.0),
            Sexpr::Str("a\"b\n".into()),
            Sexpr::Char(' '),
            Sexpr::Char('x'),
            Sexpr::List(vec![]),
        ]);
        assert_eq!(
            e.to_string(),
            r#"(def -3 1.0e100 2.0 "a\"b\n" #\space #\x ())"#
        );
    }

    #[test]
    fn floats_always_contain_a_dot() {
        assert_eq!(format_float(1e-7), "1.0e-7");
        assert_eq!(format_float(1.5e-7), "1.5e-7");
        assert_eq!(format_float(-0.0), "-0.0");
        assert_eq!(format_float(0.1), "0.1");
    }

    #[test]
    fn non_finite_floats_print_as_hash_literals() {
        assert_eq!(format_float(f64::NAN), "#nan");
        assert_eq!(format_float(-f64::NAN), "#nan");
        assert_eq!(format_float(f64::INFINITY), "#inf");
        assert_eq!(format_float(f64::NEG_INFINITY), "#-inf");
        assert_eq!(
            Sexpr::List(vec![Sexpr::Float(f64::NAN)]).to_string(),
            "(#nan)"
        );
    }
}
