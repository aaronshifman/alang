//! Words reserved since images may have been written (Y1: `do`, `cond`, `else`, `->>`). An
//! older image whose current sources use one where it can't be written back can't be imported,
//! and nothing renames a local binder, so `alang migrate` refuses it up front with every use
//! listed.
//!
//! What can't be written back is a whole symbol that is a keyword: a local binder, a type
//! variable, a top-level name such as `(def do 1)` and its callers' `(do x)`, or an operation of
//! a top-level effect. A namespaced name ending in one (`geo.do`) is not a use: view and export
//! print it in full where its short name would be the keyword (`resolve::Resolver::shortest`),
//! so it reads back.
//!
//! Libraries' sources are scanned too. A keyword changes how a source parses: a re-installed
//! bundle that binds `do` fails at import, and one that calls its own `(do x)` would silently
//! re-parse as sequencing. So, unlike a late built-in name, a library's use can't be kept. A
//! bundle's names are relative to its mount, so there a name that is the keyword relative to the
//! library's mount (`lib.geo.do` in `lib.geo`, which its bundle defines as `do`) is a use too.

use alang_syntax::{Diagnostic, Sexpr, read_all};
use rusqlite::Connection;

use crate::db::{
    DbResult, KEYWORDS_SINCE, Kind, OLDER_ALANG_HINT, name_source, names, user_version,
};
use crate::libs::{all_libs, relative, under};

/// The keywords Y1 added.
pub(crate) const LATE_KEYWORDS: &[&str] = &["do", "cond", "else", "->>"];

/// The late keywords among `forms`' symbols, each once, in `LATE_KEYWORDS` order. A symbol is
/// one when it is the keyword, or when it is under one of `mounts` and is the keyword relative to
/// it (its library's bundle writes it so).
fn late_words(forms: &[Sexpr], mounts: &[&str]) -> Vec<&'static str> {
    let mut found = [false; LATE_KEYWORDS.len()];
    let mut work: Vec<&Sexpr> = forms.iter().collect();
    while let Some(s) = work.pop() {
        match s {
            Sexpr::Symbol(n) => {
                let spellings =
                    std::iter::once(n.as_str()).chain(mounts.iter().filter_map(|m| relative(m, n)));
                for w in spellings {
                    if let Some(i) = LATE_KEYWORDS.iter().position(|k| *k == w) {
                        found[i] = true;
                    }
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

impl Use {
    /// ``term `walk` (uses `do`)``, with `` in library `lib.geo` `` under a mount.
    fn described(&self) -> String {
        match &self.library {
            Some(l) => format!("{} in library `{l}`", self.what),
            None => self.what.clone(),
        }
    }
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
            // The mounts whose bundles hold this name (a nested library's parents' too).
            let within: Vec<&str> = mounts
                .iter()
                .map(String::as_str)
                .filter(|m| under(m, &name))
                .collect();
            let words = late_words(&forms, &within);
            if words.is_empty() {
                continue;
            }
            let listed: Vec<String> = words.iter().map(|w| format!("`{w}`")).collect();
            // As `refuse_late_builtins` names them.
            let what = match kind {
                Kind::Data => "type",
                k => k.as_str(),
            };
            out.push(Use {
                what: format!("{what} `{name}` (uses {})", listed.join(", ")),
                library: within.first().map(|m| m.to_string()),
            });
        }
    }
    Ok(out)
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
    // The user's names can be renamed; a library's sources are its author's.
    let user = found.iter().any(|u| u.library.is_none());
    let hint = if libraries.is_empty() {
        OLDER_ALANG_HINT.to_string()
    } else {
        let list: Vec<String> = libraries.iter().map(|l| format!("`{l}`")).collect();
        let which = if list.len() == 1 {
            "library"
        } else {
            "libraries"
        };
        let upgrade = format!(
            "upgrade or remove {which} {} with the alang that wrote this image",
            list.join(", ")
        );
        if user {
            format!("{OLDER_ALANG_HINT}; {upgrade}")
        } else {
            format!("{upgrade}, then migrate again")
        }
    };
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
        late_words(&read_all(src).unwrap(), &[])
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

    // A namespaced name ending in a keyword prints in full where its short name would be the
    // keyword, so it reads back and is not a use.
    #[test]
    fn strings_namespaced_names_and_other_words_are_not_uses() {
        assert!(words("(def geo.do \"do cond\")\n(def w (fn (done) (-> done)))").is_empty());
    }

    #[test]
    fn a_name_that_is_a_keyword_relative_to_its_library_is_a_use() {
        let forms =
            read_all("(def lib.geo.twice (fn (x) (lib.geo.do (lib.geo.sub.cond x))))").unwrap();
        assert_eq!(late_words(&forms, &["lib.geo"]), ["do"]);
        assert!(late_words(&forms, &[]).is_empty());
    }
}
