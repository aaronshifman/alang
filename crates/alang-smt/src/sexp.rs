//! S-expressions as SMT solvers print them: atoms, `|quoted|` symbols, `"strings"` and lists.

/// One s-expression read from solver output.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Sexp {
    /// A symbol or literal token as written (`sat`, `#b0101`, `@sync`); `|quoted|` symbols
    /// are stored without their bars.
    Atom(String),
    /// A string literal, with `""` unescaped to `"`.
    Str(String),
    /// A parenthesised list.
    List(Vec<Sexp>),
}

impl Sexp {
    /// The atom's text, if this is an atom.
    pub fn atom(&self) -> Option<&str> {
        match self {
            Sexp::Atom(a) => Some(a),
            _ => None,
        }
    }
}

impl std::fmt::Display for Sexp {
    /// Writes the expression back as SMT-LIB text (atoms needing it get bars back).
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Sexp::Atom(a) => {
                if a.is_empty() || a.chars().any(ends_atom) {
                    write!(f, "|{a}|")
                } else {
                    f.write_str(a)
                }
            }
            Sexp::Str(s) => write!(f, "\"{}\"", s.replace('"', "\"\"")),
            Sexp::List(items) => {
                f.write_str("(")?;
                for (i, e) in items.iter().enumerate() {
                    if i > 0 {
                        f.write_str(" ")?;
                    }
                    write!(f, "{e}")?;
                }
                f.write_str(")")
            }
        }
    }
}

fn ends_atom(c: char) -> bool {
    c.is_whitespace() || matches!(c, '(' | ')' | '"' | ';' | '|')
}

/// Skips whitespace and `;` comments.
fn skip(s: &str) -> &str {
    let mut s = s;
    loop {
        let t = s.trim_start();
        if let Some(c) = t.strip_prefix(';') {
            match c.find('\n') {
                Some(i) => s = &c[i + 1..],
                None => return "",
            }
        } else {
            return t;
        }
    }
}

/// Reads one complete s-expression from the front of `s`: `Ok(Some((sexp, rest)))`, `Ok(None)`
/// when `s` holds only whitespace/comments or an incomplete expression, `Err` on a stray `)`.
pub fn read(s: &str) -> Result<Option<(Sexp, &str)>, String> {
    let s = skip(s);
    let Some(c) = s.chars().next() else {
        return Ok(None);
    };
    match c {
        ')' => Err("unexpected `)`".into()),
        '(' => {
            let mut items = Vec::new();
            let mut rest = &s[1..];
            loop {
                rest = skip(rest);
                if rest.is_empty() {
                    return Ok(None);
                }
                if let Some(r) = rest.strip_prefix(')') {
                    return Ok(Some((Sexp::List(items), r)));
                }
                match read(rest)? {
                    Some((e, r)) => {
                        items.push(e);
                        rest = r;
                    }
                    None => return Ok(None),
                }
            }
        }
        '"' => {
            let mut out = String::new();
            let mut rest = &s[1..];
            loop {
                let Some(i) = rest.find('"') else {
                    return Ok(None);
                };
                out.push_str(&rest[..i]);
                rest = &rest[i + 1..];
                if let Some(r) = rest.strip_prefix('"') {
                    // `""` inside a string is an escaped quote, but only once the next
                    // character is known: at the end of the input the string may continue.
                    out.push('"');
                    rest = r;
                } else if rest.is_empty() {
                    return Ok(None);
                } else {
                    return Ok(Some((Sexp::Str(out), rest)));
                }
            }
        }
        '|' => match s[1..].find('|') {
            Some(i) => Ok(Some((Sexp::Atom(s[1..1 + i].into()), &s[i + 2..]))),
            None => Ok(None),
        },
        _ => match s.find(ends_atom) {
            Some(i) => Ok(Some((Sexp::Atom(s[..i].into()), &s[i..]))),
            // The atom may continue in input not yet read.
            None => Ok(None),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_atoms_lists_strings_and_quoted_symbols() {
        let (e, rest) = read(" (a |x y| \"q\"\"t\" (b)) tail").unwrap().unwrap();
        assert_eq!(
            e,
            Sexp::List(vec![
                Sexp::Atom("a".into()),
                Sexp::Atom("x y".into()),
                Sexp::Str("q\"t".into()),
                Sexp::List(vec![Sexp::Atom("b".into())]),
            ])
        );
        assert_eq!(rest, " tail");
    }

    #[test]
    fn incomplete_input_reads_nothing() {
        assert_eq!(read("(a (b").unwrap(), None);
        assert_eq!(read("  ; c\n").unwrap(), None);
        assert!(read(")").is_err());
    }

    #[test]
    fn skips_comments_and_reads_atoms_at_a_line_end() {
        let (e, rest) = read("; note\nsat\n").unwrap().unwrap();
        assert_eq!(e, Sexp::Atom("sat".into()));
        assert_eq!(rest, "\n");
        assert_eq!(read("\"open").unwrap(), None);
        assert_eq!(read("\"a\"").unwrap(), None);
        assert_eq!(read("|open").unwrap(), None);
    }

    #[test]
    fn displays_as_smt_text() {
        let (e, _) = read("((x #b01) (|a b| \"q\"\"\")) ").unwrap().unwrap();
        assert_eq!(e.to_string(), "((x #b01) (|a b| \"q\"\"\"))");
    }
}
