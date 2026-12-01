//! Words reserved since images may have been written (Y1: `do`, `cond`, `else`, `->>`). An
//! older image whose current sources use one as a name can't be imported, and nothing renames
//! a local binder, so `alang migrate` refuses it up front with every use listed.
//!
//! Libraries' sources are scanned too. A keyword changes how a source parses: a re-installed
//! bundle that binds `do` fails at import, and one that calls its own `(do x)` would silently
//! re-parse as sequencing. So, unlike a late built-in name, a library's use can't be kept.

use alang_syntax::{Diagnostic, Sexpr, read_all};
use rusqlite::Connection;

use crate::db::{
    DbResult, KEYWORDS_SINCE, Kind, OLDER_ALANG_HINT, name_source, names, user_version,
};
use crate::libs::{all_libs, under};

/// The keywords Y1 added.
pub(crate) const LATE_KEYWORDS: &[&str] = &["do", "cond", "else", "->>"];

/// The late keywords among `forms`' symbols, each once, in `LATE_KEYWORDS` order.
fn late_words(forms: &[Sexpr]) -> Vec<&'static str> {
    let mut found = [false; LATE_KEYWORDS.len()];
    let mut work: Vec<&Sexpr> = forms.iter().collect();
    while let Some(s) = work.pop() {
        match s {
            Sexpr::Symbol(n) => {
                if let Some(i) = LATE_KEYWORDS.iter().position(|k| k == n) {
                    found[i] = true;
                }
            }
            Sexpr::List(xs) | Sexpr::Bracket(xs) => work.extend(xs),
            _ => {}
        }
    }
    LATE_KEYWORDS
        .iter()
        .zip(found)
        .filter_map(|(k, f)| f.then_some(*k))
        .collect()
}

/// A current name whose stored source uses a late keyword.
struct Use {
    /// ``term `walk` (uses `do`)``.
    what: String,
    /// The mount of the library it is in, if any.
    library: Option<String>,
}

/// Every current name, libraries' included, whose stored source uses a late keyword; none for an
/// image in the Y1 format or later.
fn late_keyword_uses(conn: &Connection) -> DbResult<Vec<Use>> {
    if user_version(conn)? >= KEYWORDS_SINCE {
        return Ok(Vec::new());
    }
    let mounts: Vec<String> = all_libs(conn)?.into_iter().map(|l| l.mount).collect();
    let mut out = Vec::new();
    for kind in Kind::ALL {
        for (name, _) in names(conn, kind)? {
            let Some(src) = name_source(conn, kind, &name)? else {
                continue;
            };
            // A source this reader can't read fails the import with its own error.
            let Ok(forms) = read_all(&src) else { continue };
            let words = late_words(&forms);
            if words.is_empty() {
                continue;
            }
            let listed: Vec<String> = words.iter().map(|w| format!("`{w}`")).collect();
            out.push(Use {
                what: format!("{} `{name}` (uses {})", kind.as_str(), listed.join(", ")),
                library: mounts.iter().find(|m| under(m, &name)).cloned(),
            });
        }
    }
    Ok(out)
}

impl Use {
    /// ``term `walk` (uses `do`)``, with `` in library `lib.geo` `` under a mount.
    fn described(&self) -> String {
        match &self.library {
            Some(l) => format!("{} in library `{l}`", self.what),
            None => self.what.clone(),
        }
    }
}

/// `parse.reserved_word` listing every `late_keyword_uses`, if any. Reads only.
pub(crate) fn refuse_late_keywords(conn: &Connection) -> DbResult<()> {
    let found = late_keyword_uses(conn)?;
    if found.is_empty() {
        return Ok(());
    }
    let mut libraries: Vec<&str> = found.iter().filter_map(|u| u.library.as_deref()).collect();
    libraries.sort();
    libraries.dedup();
    let mut hint = OLDER_ALANG_HINT.to_string();
    if !libraries.is_empty() {
        let list: Vec<String> = libraries.iter().map(|l| format!("`{l}`")).collect();
        let which = if list.len() == 1 {
            "library"
        } else {
            "libraries"
        };
        hint.push_str(&format!(
            "; a library's sources are its author's: upgrade or remove {which} {} with the alang \
             that wrote this image",
            list.join(", ")
        ));
    }
    Err(Diagnostic::new(
        "parse.reserved_word",
        format!(
            "this codebase's sources use words that are now keywords: {}",
            found
                .iter()
                .map(Use::described)
                .collect::<Vec<_>>()
                .join(", ")
        ),
    )
    .hint(hint))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(src: &str) -> Vec<&'static str> {
        late_words(&read_all(src).unwrap())
    }

    #[test]
    fn a_keyword_inside_a_nested_list_is_found() {
        assert_eq!(words("(def w (fn (x) (f (g (h do)))))"), ["do"]);
    }

    #[test]
    fn a_keyword_inside_a_bracket_is_found() {
        assert_eq!(words("(def t : (-> Int (! [cond] Int)) 1)"), ["cond"]);
    }

    #[test]
    fn each_keyword_is_listed_once() {
        assert_eq!(words("(def w (fn (do) (do (do do))))\n(def v do)"), ["do"]);
    }

    #[test]
    fn keywords_are_listed_in_late_keywords_order() {
        assert_eq!(
            words("(def w (fn (->> else) (cond (do ->>) else)))"),
            ["do", "cond", "else", "->>"]
        );
    }

    #[test]
    fn strings_namespaced_names_and_other_words_are_not_uses() {
        assert!(words("(def geo.do \"do cond\")\n(def w (fn (done) (-> done)))").is_empty());
    }
}
