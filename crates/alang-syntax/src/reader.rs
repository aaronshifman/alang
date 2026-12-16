//! Text → `Sexpr`. Reader errors carry a byte offset into the source, its line and column, and
//! (for a source of top-level forms) the form they are in or after.

use crate::convert::{INT_MAX, INT_MIN};
use crate::diag::Diagnostic;
use crate::sexpr::{CHAR_NAMES, Sexpr};

/// Reads every top-level form in `src`.
pub fn read_all(src: &str) -> Result<Vec<Sexpr>, Diagnostic> {
    read_forms(src, true)
}

/// `read_all` for input that is one expression or type (perhaps after directives), not a file
/// of forms: an error gives its line and column but names no top-level form.
pub(crate) fn read_one(src: &str) -> Result<Vec<Sexpr>, Diagnostic> {
    read_forms(src, false)
}

/// Reads every form in `src`; an error names the top-level form it is in or after only when
/// `numbered`.
fn read_forms(src: &str, numbered: bool) -> Result<Vec<Sexpr>, Diagnostic> {
    let mut r = Reader {
        src,
        pos: 0,
        depth: 0,
        holes: 0,
        hole_tokens: None,
        spans: None,
    };
    let mut out = Vec::new();
    loop {
        r.skip_ws();
        if r.peek().is_none() {
            return Ok(out);
        }
        // A stray closer is the only error raised at depth 0 (`read`'s `')' | ']'` arm);
        // `read_seq`'s errors happen inside a list, at depth >= 1, since it never decrements
        // `depth` on an error path. `read`'s stray-`}` arm needs `holes > 0`, so it is inside
        // an interpolated string, also at depth >= 1.
        let done = out.len();
        let form = r.read().map_err(|d| {
            let stray = d.code == "parse.unbalanced" && r.depth == 0;
            locate(src, d, numbered.then_some(done), stray)
        })?;
        out.push(form);
    }
}

/// Where a hole token sits in a source (TH1): byte range and 1-based line/column (in chars).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HoleSpan {
    pub start: usize,
    pub end: usize,
    pub line: u32,
    pub column: u32,
}

/// The typed-hole tokens of `src` (symbols starting with `?`), in text order: outside string
/// text and comments; tokens inside #f"{…}" count.
pub fn hole_spans(src: &str) -> Result<Vec<HoleSpan>, Diagnostic> {
    let mut r = Reader {
        src,
        pos: 0,
        depth: 0,
        holes: 0,
        hole_tokens: Some(Vec::new()),
        spans: None,
    };
    loop {
        r.skip_ws();
        if r.peek().is_none() {
            break;
        }
        r.read().map_err(|d| {
            let stray = d.code == "parse.unbalanced" && r.depth == 0;
            locate(src, d, None, stray)
        })?;
    }
    Ok(r.hole_tokens
        .unwrap_or_default()
        .into_iter()
        .map(|(start, end)| {
            let before = &src[..start];
            HoleSpan {
                start,
                end,
                line: before.matches('\n').count() as u32 + 1,
                column: before.rsplit('\n').next().unwrap_or("").chars().count() as u32 + 1,
            }
        })
        .collect())
}

/// `d` with the line and column (1-based, in chars) of its offset, and, given `forms_done`
/// (how many forms were read before it), the top-level form it is in, after or before.
fn locate(src: &str, d: Diagnostic, forms_done: Option<usize>, stray: bool) -> Diagnostic {
    debug_assert!(
        d.offset.is_some(),
        "a reader error without an offset: {d:?}"
    );
    let Some(off) = d.offset else { return d };
    let mut end = off.min(src.len());
    while !src.is_char_boundary(end) {
        end -= 1;
    }
    let before = &src[..end];
    let line = before.matches('\n').count() as u32 + 1;
    let column = before.rsplit('\n').next().unwrap_or("").chars().count() as u32 + 1;
    let mut d = d.at_line_col(line, column);
    let which = match forms_done {
        None => String::new(),
        Some(0) if stray => "before any top-level form, ".to_string(),
        Some(n) if stray => format!("after top-level form {n}, "),
        Some(n) => format!("in top-level form {}, ", n + 1),
    };
    d.message = format!("{} ({which}line {line}, column {column})", d.message);
    d
}

const HASH_HINT: &str = "a `#` literal is #\\a (a char), #x\"00ff\" (bytes), #f\"n = {(show n)}\" (an interpolated String), #nan, #inf or #-inf";

fn is_delim(c: char) -> bool {
    c.is_whitespace() || matches!(c, '(' | ')' | '[' | ']' | '"' | ';')
}

/// Maximum list nesting depth the reader accepts.
pub const MAX_DEPTH: usize = 1024;

/// True when the token starts like a number: a digit, or `-` followed by a digit.
fn starts_numeric(tok: &str) -> bool {
    tok.strip_prefix('-')
        .unwrap_or(tok)
        .starts_with(|c: char| c.is_ascii_digit())
}

/// True exactly when `read_all(s)` yields `[Sexpr::Symbol(s)]`.
pub fn is_valid_symbol(s: &str) -> bool {
    !s.is_empty() && !s.contains(is_delim) && !s.starts_with('#') && !starts_numeric(s)
}

fn looks_like_int(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// `DIGITS.DIGITS` with an optional `e[+-]DIGITS` exponent.
fn looks_like_float(s: &str) -> bool {
    let (mant, exp) = match s.find(['e', 'E']) {
        Some(i) => (&s[..i], Some(&s[i + 1..])),
        None => (s, None),
    };
    let Some((whole, frac)) = mant.split_once('.') else {
        return false;
    };
    let exp_ok = match exp {
        None => true,
        Some(e) => looks_like_int(e.strip_prefix(['+', '-']).unwrap_or(e)),
    };
    looks_like_int(whole) && looks_like_int(frac) && exp_ok
}

struct Reader<'a> {
    src: &'a str,
    pos: usize,
    depth: usize,
    /// How many `#f"{…}"` holes enclose the reader. Inside a hole, `}` never belongs to a
    /// token (a symbol, a `#` literal or a char body), at any list depth, and a stray one is
    /// `parse.unbalanced`. The hole's own closing `}` is consumed by `read_interpolated`.
    holes: usize,
    /// The byte ranges of the typed-hole tokens read so far (TH1: symbols starting with `?`),
    /// when they are being collected (`hole_spans`). Not the interpolation `holes` above.
    hole_tokens: Option<Vec<(usize, usize)>>,
    /// When spans are being collected (`read_spanned`): a stack of the kids of each node being
    /// read, innermost last; the bottom entry collects the top-level forms.
    spans: Option<Vec<Vec<SpanNode>>>,
}

/// Where a node read from a source sits (W1b fixes): its byte range, and one kid per item of a
/// list written in the text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SpanNode {
    pub(crate) start: usize,
    pub(crate) end: usize,
    /// The node is a list the reader built, not one in the text (an interpolated string's
    /// `string-append`s): its items have no spans, and `kids` is empty.
    pub(crate) synthetic: bool,
    pub(crate) kids: Vec<SpanNode>,
}

/// Every top-level form of `src` with the span tree of its tokens and lists (W1b).
pub(crate) fn read_spanned(src: &str) -> Result<Vec<(Sexpr, SpanNode)>, Diagnostic> {
    let mut r = Reader {
        src,
        pos: 0,
        depth: 0,
        holes: 0,
        hole_tokens: None,
        spans: Some(vec![Vec::new()]),
    };
    let mut out = Vec::new();
    loop {
        r.skip_ws();
        if r.peek().is_none() {
            return Ok(out);
        }
        let s = r.read()?;
        let node = r
            .spans
            .as_mut()
            .and_then(|st| st.first_mut())
            .and_then(Vec::pop)
            .expect("a span per form");
        out.push((s, node));
    }
}

impl Reader<'_> {
    fn peek(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += c.len_utf8();
        Some(c)
    }

    fn err(&self, code: &str, msg: impl Into<String>, at: usize) -> Diagnostic {
        Diagnostic::new(code, msg).at_offset(at)
    }

    /// Whether `c` ends a symbol or `#` token: a delimiter, or `}` inside an interpolation hole.
    fn ends_atom(&self, c: char) -> bool {
        is_delim(c) || (self.holes > 0 && c == '}')
    }

    fn skip_ws(&mut self) {
        loop {
            match self.peek() {
                Some(c) if c.is_whitespace() => {
                    self.bump();
                }
                Some(';') => {
                    while let Some(c) = self.bump() {
                        if c == '\n' {
                            break;
                        }
                    }
                }
                _ => return,
            }
        }
    }

    fn read(&mut self) -> Result<Sexpr, Diagnostic> {
        self.skip_ws();
        let start = self.pos;
        if self.spans.is_some() {
            self.span_open();
        }
        let r = match self.peek() {
            None => Err(self.err("parse.unexpected_eof", "expected an expression", start)),
            Some('(') => self.read_seq(start, ')').map(Sexpr::List),
            Some('[') => self.read_seq(start, ']').map(Sexpr::Bracket),
            Some(c @ (')' | ']')) => {
                Err(self.err("parse.unbalanced", format!("unexpected '{c}'"), start))
            }
            Some('}') if self.holes > 0 => {
                Err(self.err("parse.unbalanced", "unexpected '}'", start))
            }
            Some('"') => self.read_string(start),
            Some('#') => self.read_hash(start),
            Some(_) => self.read_atom(start),
        };
        if self.spans.is_some() {
            self.span_close(start, r.is_ok());
        }
        r
    }

    /// Starts collecting the kids of the node `read` is reading (`read_spanned`).
    #[inline(never)]
    fn span_open(&mut self) {
        if let Some(st) = &mut self.spans {
            st.push(Vec::new());
        }
    }

    /// Ends the node `read` began at `start`: when it read, it becomes a kid of its parent.
    #[inline(never)]
    fn span_close(&mut self, start: usize, ok: bool) {
        let end = self.pos;
        // `read_interpolated` is the only reader of a list that is not in the text.
        let synthetic = self.src[start..].starts_with("#f\"");
        if let Some(st) = &mut self.spans {
            let mut kids = st.pop().unwrap_or_default();
            if synthetic {
                kids.clear();
            }
            if let (true, Some(parent)) = (ok, st.last_mut()) {
                parent.push(SpanNode {
                    start,
                    end,
                    synthetic,
                    kids,
                });
            }
        }
    }

    /// A `(`…`)` or `[`…`]` sequence starting at `start`, closed by `close`. The other closer is
    /// `parse.unbalanced`.
    fn read_seq(&mut self, start: usize, close: char) -> Result<Vec<Sexpr>, Diagnostic> {
        if self.depth >= MAX_DEPTH {
            return Err(self.too_deep(start));
        }
        let open = if close == ')' { '(' } else { '[' };
        self.depth += 1;
        self.bump();
        let mut items = Vec::new();
        loop {
            self.skip_ws();
            let at = self.pos;
            match self.peek() {
                None => {
                    return Err(self.err(
                        "parse.unexpected_eof",
                        format!("unclosed '{open}'"),
                        start,
                    ));
                }
                Some(c) if c == close => {
                    self.bump();
                    self.depth -= 1;
                    return Ok(items);
                }
                Some(c @ (')' | ']')) => {
                    return Err(self.err("parse.unbalanced", format!("unexpected '{c}'"), at));
                }
                Some(_) => items.push(self.read()?),
            }
        }
    }

    fn read_string(&mut self, start: usize) -> Result<Sexpr, Diagnostic> {
        self.bump(); // opening quote
        let mut s = String::new();
        loop {
            let at = self.pos;
            match self.bump() {
                None => return Err(self.err("parse.unexpected_eof", "unterminated string", start)),
                Some('"') => return Ok(Sexpr::Str(s)),
                Some('\\') => s.push(self.escape(at, start, "string")?),
                Some(c) => s.push(c),
            }
        }
    }

    /// The character after a `\` in a string at `at` (`start`: the literal's start).
    #[inline(never)]
    fn escape(&mut self, at: usize, start: usize, what: &str) -> Result<char, Diagnostic> {
        match self.bump() {
            None => Err(self.err(
                "parse.unexpected_eof",
                format!("unterminated {what}"),
                start,
            )),
            Some('n') => Ok('\n'),
            Some('t') => Ok('\t'),
            Some('r') => Ok('\r'),
            Some('"') => Ok('"'),
            Some('\\') => Ok('\\'),
            _ => Err(self
                .err("parse.bad_escape", "unknown escape sequence", at)
                .hint(r#"valid escapes: \n \t \r \" \\"#)),
        }
    }

    /// `#\c` (a char), `#x"…"` (bytes), or `#nan`, `#inf`, `#-inf`.
    fn read_hash(&mut self, start: usize) -> Result<Sexpr, Diagnostic> {
        self.bump(); // '#'
        match self.peek() {
            None => Err(self.err("parse.unexpected_eof", "unterminated `#` literal", start)),
            Some('\\') => {
                self.bump();
                self.read_char_body(start)
            }
            Some('x') if self.src[self.pos..].starts_with("x\"") => {
                self.bump(); // 'x'
                self.read_bytes(start)
            }
            Some('f') if self.src[self.pos..].starts_with("f\"") => {
                self.bump(); // 'f'
                self.read_interpolated(start)
            }
            Some(_) => {
                let at = self.pos;
                while self.peek().is_some_and(|c| !self.ends_atom(c)) {
                    self.bump();
                }
                match &self.src[at..self.pos] {
                    "nan" => Ok(Sexpr::Float(f64::NAN)),
                    "inf" => Ok(Sexpr::Float(f64::INFINITY)),
                    "-inf" => Ok(Sexpr::Float(f64::NEG_INFINITY)),
                    tok => Err(self
                        .err(
                            "parse.bad_literal",
                            format!("`#{tok}` is not a literal"),
                            start,
                        )
                        .hint(HASH_HINT)),
                }
            }
        }
    }

    /// The most pieces an interpolated string read at the current depth may have: the
    /// expansion nests one `string-append` per piece after the first, from this level down.
    ///
    /// The bound is per literal: `self.depth` counts the reader's nesting, not the
    /// `string-append`s of the literals around it. So a `#f` in the last hole of a many-piece
    /// `#f` (and so on) can build a Sexpr far deeper than `MAX_DEPTH`. That is left to convert:
    /// `expr_at` bounds the total desugared depth and refuses it with `parse.too_deep`.
    fn max_pieces(&self) -> usize {
        MAX_DEPTH + 2 - self.depth
    }

    fn too_many_pieces(&self, n: usize) -> bool {
        n > self.max_pieces()
    }

    #[inline(never)]
    fn too_many_pieces_error(&self, at: usize) -> Diagnostic {
        self.err("parse.too_deep", "interpolated string has too many pieces", at)
            .hint(format!(
                "an interpolated string nests one string-append per piece; it may have at most {} pieces here: split it",
                self.max_pieces()
            ))
    }

    #[inline(never)]
    fn unterminated_interpolation(&self, start: usize) -> Diagnostic {
        self.err(
            "parse.unexpected_eof",
            "unterminated interpolated string",
            start,
        )
    }

    /// A `parse.bad_interpolation` at the offending brace `at`.
    #[inline(never)]
    fn bad_interpolation(&self, msg: &str, at: usize) -> Diagnostic {
        self.err("parse.bad_interpolation", msg, at)
            .hint("in #f\"…\", {EXPR} inserts a String; write {{ and }} for braces")
    }

    /// The body of `#f"…"` (Y1): literal text with string escapes plus `{{` `}}`, and holes
    /// `{EXPR}` of one expression each, read as source. Expands to `(string-append P1 (… Pn))`
    /// over the non-empty pieces: `""` for none, the string for one literal, `(the String H)`
    /// for one hole. Holes nest, within MAX_DEPTH.
    fn read_interpolated(&mut self, start: usize) -> Result<Sexpr, Diagnostic> {
        if self.depth >= MAX_DEPTH {
            return Err(self.too_deep(start));
        }
        self.depth += 1;
        self.bump(); // opening quote
        let mut pieces: Vec<Sexpr> = Vec::new();
        let mut lit = String::new();
        let mut lit_at = self.pos;
        loop {
            let at = self.pos;
            if lit.is_empty() {
                lit_at = at;
            }
            match self.bump() {
                None => return Err(self.unterminated_interpolation(start)),
                Some('"') => break,
                Some('\\') => lit.push(self.escape(at, start, "interpolated string")?),
                Some('{') if self.peek() == Some('{') => {
                    self.bump();
                    lit.push('{');
                }
                Some('}') if self.peek() == Some('}') => {
                    self.bump();
                    lit.push('}');
                }
                Some('}') => {
                    return Err(self.bad_interpolation("a lone `}`: write }} for a brace", at));
                }
                Some('{') => {
                    self.skip_ws();
                    if self.peek() == Some('}') {
                        return Err(
                            self.bad_interpolation("an empty hole: write {{}} for braces", at)
                        );
                    }
                    if self.peek().is_none() {
                        return Err(
                            self.bad_interpolation("a hole holds one expression, then `}`", at)
                        );
                    }
                    self.holes += 1;
                    let e = self.read()?;
                    self.holes -= 1;
                    self.skip_ws();
                    if self.peek() != Some('}') {
                        return Err(
                            self.bad_interpolation("a hole holds one expression, then `}`", at)
                        );
                    }
                    self.bump();
                    if !lit.is_empty() {
                        pieces.push(Sexpr::Str(std::mem::take(&mut lit)));
                        if self.too_many_pieces(pieces.len()) {
                            return Err(self.too_many_pieces_error(lit_at));
                        }
                    }
                    pieces.push(e);
                    if self.too_many_pieces(pieces.len()) {
                        return Err(self.too_many_pieces_error(at));
                    }
                }
                Some(c) => lit.push(c),
            }
        }
        if !lit.is_empty() {
            pieces.push(Sexpr::Str(lit));
            if self.too_many_pieces(pieces.len()) {
                return Err(self.too_many_pieces_error(lit_at));
            }
        }
        self.depth -= 1;
        Ok(Self::string_append(pieces))
    }

    /// The right-nested `string-append` of `pieces` (see `read_interpolated`).
    fn string_append(mut pieces: Vec<Sexpr>) -> Sexpr {
        let sym = |s: &str| Sexpr::Symbol(s.to_string());
        let Some(mut acc) = pieces.pop() else {
            return Sexpr::Str(String::new());
        };
        if pieces.is_empty() {
            return match acc {
                s @ Sexpr::Str(_) => s,
                hole => Sexpr::List(vec![sym("the"), sym("String"), hole]),
            };
        }
        while let Some(p) = pieces.pop() {
            acc = Sexpr::List(vec![sym("string-append"), p, acc]);
        }
        acc
    }

    #[inline(never)]
    fn too_deep(&self, start: usize) -> Diagnostic {
        self.err("parse.too_deep", "expression is nested too deeply", start)
            .hint(format!("maximum nesting depth is {MAX_DEPTH}"))
    }

    /// The body of `#x"…"`: hex digit pairs, either case, nothing else.
    fn read_bytes(&mut self, start: usize) -> Result<Sexpr, Diagnostic> {
        self.bump(); // opening quote
        let bad = |r: &Self, why: String| {
            r.err(
                "parse.bad_literal",
                format!("bad bytes literal: {why}"),
                start,
            )
            .hint("write bytes as hex pairs, e.g. `#x\"00ff\"`")
        };
        let mut out = Vec::new();
        let mut hi: Option<u8> = None;
        loop {
            match self.bump() {
                None => {
                    return Err(self.err(
                        "parse.unexpected_eof",
                        "unterminated bytes literal",
                        start,
                    ));
                }
                Some('"') if hi.is_none() => return Ok(Sexpr::Bytes(out)),
                Some('"') => return Err(bad(self, "an odd number of hex digits".into())),
                Some(c) => {
                    let Some(d) = c.to_digit(16) else {
                        return Err(bad(self, format!("`{c}` is not a hex digit")));
                    };
                    match hi.take() {
                        None => hi = Some(d as u8),
                        Some(h) => out.push(h << 4 | d as u8),
                    }
                }
            }
        }
    }

    fn read_char_body(&mut self, start: usize) -> Result<Sexpr, Diagnostic> {
        let Some(first) = self.bump() else {
            return Err(self.err(
                "parse.unexpected_eof",
                "unterminated character literal",
                start,
            ));
        };
        // The rest of the literal, up to a delimiter: empty for one character, else a name.
        let mut word = String::from(first);
        while let Some(n) = self.peek().filter(|n| !self.ends_atom(*n)) {
            word.push(n);
            self.bump();
        }
        if word.chars().count() == 1 {
            return Ok(Sexpr::Char(first));
        }
        CHAR_NAMES
            .iter()
            .find(|(name, _)| *name == word)
            .map(|(_, ch)| Sexpr::Char(*ch))
            .ok_or_else(|| {
                self.err(
                    "parse.bad_char",
                    format!("unknown character literal `#\\{word}`"),
                    start,
                )
                .hint(
                    "a character literal is one character, written as itself (`#\\a`, `#\\é`), \
                     or a name: space newline tab return",
                )
            })
    }

    fn read_atom(&mut self, start: usize) -> Result<Sexpr, Diagnostic> {
        while self.peek().is_some_and(|c| !self.ends_atom(c)) {
            self.bump();
        }
        if self.pos == start {
            // An atom is never empty: refusing here keeps a reader loop from spinning in place.
            return Err(self.err("parse.bad_literal", "expected an expression", start));
        }
        let tok = &self.src[start..self.pos];
        if !starts_numeric(tok) {
            if let Some(spans) = &mut self.hole_tokens
                && tok.starts_with('?')
            {
                spans.push((start, self.pos));
            }
            return Ok(Sexpr::Symbol(tok.to_string()));
        }
        let digits = tok.strip_prefix('-').unwrap_or(tok);
        if looks_like_int(digits) {
            tok.parse().map(Sexpr::Int).map_err(|_| {
                self.err(
                    "parse.int_out_of_range",
                    format!("integer literal `{tok}` does not fit in a 63-bit Int"),
                    start,
                )
                .expected(format!("{INT_MIN}..={INT_MAX}"))
            })
        } else if looks_like_float(digits) {
            match tok.parse::<f64>() {
                Ok(x) if x.is_finite() => Ok(Sexpr::Float(x)),
                _ => Err(self
                    .err(
                        "parse.bad_literal",
                        format!("bad float literal `{tok}`"),
                        start,
                    )
                    .hint("write infinity as #inf or #-inf")),
            }
        } else {
            Err(self
                .err(
                    "parse.bad_literal",
                    format!("`{tok}` is not a valid number"),
                    start,
                )
                .hint("symbols may not start with a digit"))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn code(src: &str) -> String {
        read_all(src).unwrap_err().code
    }

    #[test]
    fn reads_nested_lists_and_atoms() {
        let forms = read_all("(a (b -12) \"s\" 1.5 #\\x) ; trailing comment\n sym").unwrap();
        assert_eq!(
            forms,
            vec![
                Sexpr::List(vec![
                    Sexpr::sym("a"),
                    Sexpr::List(vec![Sexpr::sym("b"), Sexpr::Int(-12)]),
                    Sexpr::Str("s".into()),
                    Sexpr::Float(1.5),
                    Sexpr::Char('x'),
                ]),
                Sexpr::sym("sym"),
            ]
        );
    }

    #[test]
    fn reads_named_chars_and_escapes() {
        let forms = read_all(r#"(#\space #\newline #\( "a\"b\\c\n" 1.0e100)"#).unwrap();
        assert_eq!(
            forms,
            vec![Sexpr::List(vec![
                Sexpr::Char(' '),
                Sexpr::Char('\n'),
                Sexpr::Char('('),
                Sexpr::Str("a\"b\\c\n".into()),
                Sexpr::Float(1e100),
            ])]
        );
    }

    #[test]
    fn minus_without_digit_is_a_symbol() {
        assert_eq!(
            read_all("(- -x)").unwrap(),
            vec![Sexpr::List(vec![Sexpr::sym("-"), Sexpr::sym("-x")])]
        );
    }

    #[test]
    fn empty_input_reads_nothing() {
        assert_eq!(read_all("  ; only a comment\n").unwrap(), vec![]);
    }

    #[test]
    fn reports_errors_with_codes_and_offsets() {
        let d = read_all("  (a b").unwrap_err();
        assert_eq!(d.code, "parse.unexpected_eof");
        assert_eq!(d.offset, Some(2));
        assert_eq!(code(")"), "parse.unbalanced");
        assert_eq!(code("\"abc"), "parse.unexpected_eof");
        assert_eq!(code("\"\\q\""), "parse.bad_escape");
        assert_eq!(code("#\\bogus"), "parse.bad_char");
        assert_eq!(code("#\\a1"), "parse.bad_char");
        // The whole literal is named, not just its leading letters (review R11).
        let d = read_all("#\\xd800").unwrap_err();
        assert_eq!(d.code, "parse.bad_char");
        assert!(d.message.contains("`#\\xd800`"), "{}", d.message);
        assert!(!d.message.contains("`xd`"), "{}", d.message);
        assert!(
            d.hint.as_deref().is_some_and(|h| h.contains("newline")),
            "{d:?}"
        );
        assert_eq!(code("#t"), "parse.bad_literal");
        assert_eq!(code("99999999999999999999"), "parse.int_out_of_range");
        assert_eq!(code("1.0e999"), "parse.bad_literal");
        assert_eq!(code("1abc"), "parse.bad_literal");
        assert_eq!(code("-1a"), "parse.bad_literal");
        assert_eq!(code("\"abc\\"), "parse.unexpected_eof");
        assert_eq!(code("#"), "parse.unexpected_eof");
    }

    #[test]
    fn nesting_depth_is_limited() {
        let deep = |n: usize| format!("{}{}", "(".repeat(n), ")".repeat(n));
        // Debug-build reader frames are large; use a bigger stack than the default test thread.
        std::thread::Builder::new()
            .stack_size(32 << 20)
            .spawn(move || {
                assert!(read_all(&deep(1000)).is_ok());
                let d = read_all(&deep(1100)).unwrap_err();
                assert_eq!(d.code, "parse.too_deep");
                assert_eq!(d.offset, Some(MAX_DEPTH));
                assert_eq!(code(&"(".repeat(20000)), "parse.too_deep");
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn symbol_validity() {
        for ok in [
            "a", "+", "-", "-x", "eq?", "a.b", "a#b", "λ", "a\\b", "x:y", "a|b", "->",
        ] {
            assert!(is_valid_symbol(ok), "{ok:?} should be valid");
            assert_eq!(read_all(ok).unwrap(), vec![Sexpr::Symbol(ok.to_string())]);
        }
        for bad in [
            "", "a b", "1", "-1", "1a", "a;b", "#t", "#", "\"a", "a(b", "a)b", "a\"b", "a\nb",
        ] {
            assert!(!is_valid_symbol(bad), "{bad:?} should be invalid");
        }
    }

    #[test]
    fn reads_non_finite_floats() {
        let forms = read_all("(#nan #inf #-inf)").unwrap();
        let Sexpr::List(xs) = &forms[0] else { panic!() };
        let bits: Vec<u64> = xs
            .iter()
            .map(|x| match x {
                Sexpr::Float(f) => f.to_bits(),
                other => panic!("{other:?}"),
            })
            .collect();
        assert_eq!(
            bits,
            [
                f64::NAN.to_bits(),
                f64::INFINITY.to_bits(),
                f64::NEG_INFINITY.to_bits()
            ]
        );
    }

    #[test]
    fn unknown_hash_literals_are_bad_literals() {
        for bad in ["#t", "#nope", "#-nan", "#NaN", "#infinity", "#(", "#x"] {
            let d = read_all(bad).unwrap_err();
            assert_eq!(d.code, "parse.bad_literal", "{bad}");
            assert!(d.hint.as_deref().unwrap().contains("#nan"), "{bad}");
        }
        let d = read_all("1.0e999").unwrap_err();
        assert_eq!(d.code, "parse.bad_literal");
        assert!(d.hint.as_deref().unwrap().contains("#inf"));
    }

    #[test]
    fn reads_bytes_literals() {
        assert_eq!(
            read_all(r#"(#x"" #x"00ff10" #x"ABcd")"#).unwrap(),
            vec![Sexpr::List(vec![
                Sexpr::Bytes(vec![]),
                Sexpr::Bytes(vec![0x00, 0xff, 0x10]),
                Sexpr::Bytes(vec![0xab, 0xcd]),
            ])]
        );
        assert_eq!(Sexpr::Bytes(vec![0xAB, 0x01]).to_string(), "#x\"ab01\"");
        for bad in [r#"#x"0""#, r#"#x"0g""#, r#"#x"00 11""#, "#x", r#"#xy"00""#] {
            let d = read_all(bad).unwrap_err();
            assert_eq!(d.code, "parse.bad_literal", "{bad}");
        }
        assert!(
            read_all(r#"#x"0""#)
                .unwrap_err()
                .hint
                .unwrap()
                .contains("hex pairs")
        );
        assert_eq!(
            read_all(r#"#x"00"#).unwrap_err().code,
            "parse.unexpected_eof"
        );
        // A bad literal is reported at its `#`.
        assert_eq!(read_all(r#"(f #x"0g")"#).unwrap_err().offset, Some(3));
        assert_eq!(read_all(r#"(f #x"0")"#).unwrap_err().offset, Some(3));
    }

    #[test]
    fn reader_errors_have_line_column_and_form() {
        let src = "(def a 1)\n(def b\n  (+ 1 2)))\n";
        let d = read_all(src).unwrap_err();
        assert_eq!(d.code, "parse.unbalanced");
        assert_eq!((d.line, d.column), (Some(3), Some(11)));
        // Form 2 closed at the second `)` on line 3, so the stray third one comes after it.
        assert!(
            d.message
                .ends_with("(after top-level form 2, line 3, column 11)"),
            "{}",
            d.message
        );
        let d = read_all("(def a 1)\n\n(def b (+ 1 2)\n").unwrap_err();
        assert_eq!(d.code, "parse.unexpected_eof");
        assert_eq!(
            (d.line, d.column),
            (Some(3), Some(1)),
            "an unclosed paren points at its opener"
        );
        assert!(
            d.message
                .ends_with("(in top-level form 2, line 3, column 1)"),
            "{}",
            d.message
        );
        let d = read_all(")").unwrap_err();
        assert!(
            d.message
                .ends_with("(before any top-level form, line 1, column 1)"),
            "{}",
            d.message
        );
        // An error inside a list is "in" its form, even a closer of the wrong kind.
        let d = read_all("(a)\n(b ]").unwrap_err();
        assert_eq!(d.code, "parse.unbalanced");
        assert!(
            d.message
                .ends_with("(in top-level form 2, line 2, column 4)"),
            "{}",
            d.message
        );
        // Columns count chars, not bytes; `offset` stays a byte offset.
        let d = read_all("(\"\u{e9}\u{e9}\" 1x)").unwrap_err();
        assert_eq!(d.code, "parse.bad_literal");
        assert_eq!((d.line, d.column, d.offset), (Some(1), Some(7), Some(8)));
    }

    /// The closing quote ends a bytes literal, like a string's: what follows is the next atom.
    #[test]
    fn a_bytes_literal_ends_at_its_quote() {
        assert_eq!(
            read_all(r#"(#x"00"abc)"#).unwrap(),
            read_all(r#"(#x"00" abc)"#).unwrap()
        );
        assert_eq!(
            read_all(r#"("a"abc)"#).unwrap(),
            read_all(r#"("a" abc)"#).unwrap()
        );
    }
}
