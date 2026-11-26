//! S-expressions as SMT solvers print them: atoms, `|quoted|` symbols, `"strings"` and lists.
//!
//! Reading and printing use explicit stacks, not recursion, and the reader caps nesting at
//! [`MAX_DEPTH`], so a model of a long list (a `(Cons … (Cons …))` chain) is either read safely
//! or refused: it can never overflow a thread's stack, here or in recursive code (such as the
//! drop glue or a decoder) that walks what was read.

use std::collections::VecDeque;

/// The deepest list nesting the reader accepts; deeper input is an error. It keeps recursive
/// walks of a read value (dropping it, decoding it) well within a 2 MiB thread stack.
pub const MAX_DEPTH: usize = 5000;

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
        // Each entry is a list being printed and the index of its next item.
        let mut stack: Vec<(&[Sexp], usize)> = Vec::new();
        let mut next = Some(self);
        loop {
            if let Some(e) = next.take() {
                match e {
                    Sexp::Atom(a) if a.is_empty() || a.chars().any(ends_atom) => {
                        write!(f, "|{a}|")?
                    }
                    Sexp::Atom(a) => f.write_str(a)?,
                    Sexp::Str(s) => write!(f, "\"{}\"", s.replace('"', "\"\""))?,
                    Sexp::List(items) => {
                        f.write_str("(")?;
                        stack.push((items, 0));
                    }
                }
            }
            let Some((items, i)) = stack.last_mut() else {
                return Ok(());
            };
            if *i == items.len() {
                f.write_str(")")?;
                stack.pop();
            } else {
                if *i > 0 {
                    f.write_str(" ")?;
                }
                next = Some(&items[*i]);
                *i += 1;
            }
        }
    }
}

fn ends_atom(c: char) -> bool {
    c.is_whitespace() || matches!(c, '(' | ')' | '"' | ';' | '|')
}

/// An incremental reader: text is fed in pieces (such as lines of solver output), and complete
/// top-level expressions come out as they finish. Only an unfinished token is ever re-scanned.
#[derive(Debug, Default)]
pub struct Reader {
    /// The lists still open, outermost first.
    stack: Vec<Vec<Sexp>>,
    /// The start of a token (atom, string, quoted symbol or comment) the input cut off.
    carry: String,
    done: VecDeque<Sexp>,
}

impl Reader {
    /// Reads `text`, continuing whatever the previous pieces left open. Err on a stray `)`,
    /// after which the reader starts afresh.
    pub fn feed(&mut self, text: &str) -> Result<(), String> {
        let mut s = std::mem::take(&mut self.carry);
        s.push_str(text);
        match self.scan(&s, false) {
            Ok(i) => {
                self.carry = s[i..].to_string();
                Ok(())
            }
            Err(m) => {
                self.stack.clear();
                Err(m)
            }
        }
    }

    /// The next complete top-level expression, if any.
    pub fn next_sexp(&mut self) -> Option<Sexp> {
        self.done.pop_front()
    }

    fn finish(&mut self, e: Sexp) {
        match self.stack.last_mut() {
            Some(top) => top.push(e),
            None => self.done.push_back(e),
        }
    }

    /// Scans `s` and returns how much of it was used: the rest is an unfinished token or, when
    /// `one` is set, the text after the first complete top-level expression.
    fn scan(&mut self, s: &str, one: bool) -> Result<usize, String> {
        let mut i = 0;
        loop {
            if one && !self.done.is_empty() {
                return Ok(i);
            }
            let t = &s[i..];
            let ws = t.len() - t.trim_start().len();
            i += ws;
            let t = &s[i..];
            let Some(c) = t.chars().next() else {
                return Ok(i);
            };
            match c {
                ';' => match t.find('\n') {
                    Some(j) => i += j + 1,
                    None => return Ok(i),
                },
                '(' => {
                    if self.stack.len() == MAX_DEPTH {
                        return Err(format!("lists nested deeper than {MAX_DEPTH}"));
                    }
                    self.stack.push(Vec::new());
                    i += 1;
                }
                ')' => {
                    let items = self.stack.pop().ok_or("unexpected `)`")?;
                    self.finish(Sexp::List(items));
                    i += 1;
                }
                '"' => {
                    let mut out = String::new();
                    let mut j = 1;
                    loop {
                        let Some(k) = t[j..].find('"') else {
                            return Ok(i);
                        };
                        out.push_str(&t[j..j + k]);
                        j += k + 1;
                        match t[j..].chars().next() {
                            // `""` is an escaped quote.
                            Some('"') => {
                                out.push('"');
                                j += 1;
                            }
                            // At the end of the input the string may yet continue with `"`.
                            None => return Ok(i),
                            Some(_) => break,
                        }
                    }
                    self.finish(Sexp::Str(out));
                    i += j;
                }
                '|' => match t[1..].find('|') {
                    Some(k) => {
                        self.finish(Sexp::Atom(t[1..1 + k].into()));
                        i += k + 2;
                    }
                    None => return Ok(i),
                },
                _ => match t.find(ends_atom) {
                    Some(k) => {
                        self.finish(Sexp::Atom(t[..k].into()));
                        i += k;
                    }
                    // The atom may continue in input not yet read.
                    None => return Ok(i),
                },
            }
        }
    }
}

/// Reads one complete s-expression from the front of `s`: `Ok(Some((sexp, rest)))`, `Ok(None)`
/// when `s` holds only whitespace/comments or an incomplete expression, `Err` on a stray `)`.
pub fn read(s: &str) -> Result<Option<(Sexp, &str)>, String> {
    let mut r = Reader::default();
    let i = r.scan(s, true)?;
    Ok(r.done.pop_front().map(|e| (e, &s[i..])))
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

    #[test]
    fn a_reader_joins_pieces_cut_anywhere() {
        let text = "(:a \"x\"\"y\") ; c\n(b |q r| (c 1)) done ";
        for cut in 0..text.len() {
            let mut r = Reader::default();
            r.feed(&text[..cut]).unwrap();
            r.feed(&text[cut..]).unwrap();
            let got: Vec<String> = std::iter::from_fn(|| r.next_sexp())
                .map(|e| e.to_string())
                .collect();
            assert_eq!(
                got,
                ["(:a \"x\"\"y\")", "(b |q r| (c 1))", "done"],
                "cut {cut}"
            );
        }
        let mut r = Reader::default();
        assert!(r.feed("a)").is_err());
        r.feed("(b)\n").unwrap();
        assert_eq!(r.next_sexp(), Some(Sexp::Atom("a".into())));
        assert_eq!(r.next_sexp().unwrap().to_string(), "(b)");
    }

    #[test]
    fn deep_nesting_reads_and_prints_without_recursion() {
        let chain = |n: usize| format!("{}nil{}", "(cons 1 ".repeat(n), ")".repeat(n));
        let text = chain(MAX_DEPTH);
        let (e, _) = read(&text).unwrap().unwrap();
        assert_eq!(e.to_string(), text);
        let mut depth = 0;
        let mut at = &e;
        while let Sexp::List(items) = at {
            depth += 1;
            at = &items[2];
        }
        assert_eq!(depth, MAX_DEPTH);
        // Past the cap, the reader refuses, however deep the input goes.
        for n in [MAX_DEPTH + 1, 200_000] {
            let e = read(&chain(n)).unwrap_err();
            assert!(e.contains("nested deeper than"), "{e}");
            let mut r = Reader::default();
            assert!(r.feed(&chain(n)).is_err());
        }
    }
}
