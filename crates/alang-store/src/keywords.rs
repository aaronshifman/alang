//! Words reserved since images may have been written (Y1: `do`, `cond`, `else`, `->>`; LR1:
//! `letrec`; TH1: every symbol that starts with `?`, now a typed hole). An older image whose
//! current sources use one where it can't be written back can't be imported, and nothing renames
//! a local binder, so `alang migrate` refuses it up front with every use listed. An image is
//! scanned only for the words reserved since its format.
//!
//! A `?` symbol is worse than a keyword: a binder `?q` fails to import, but a use of it re-reads
//! silently as a hole. So below `HOLES_SINCE` any symbol starting with `?` is a use (relative to
//! a library's mount too), wherever it stands.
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
//! A user source that calls such a library name is listed as well: upgrading or removing the
//! library breaks it.
//!
//! A name printed in full at the root for a keyword (`geo.do`, or an effect with the operation
//! `fx.do`) can't use its namespace's `internal` names there, so an older image holding one that
//! does is refused too ("ends in `do` and uses internal names"), and so is a spec of such a name
//! whose properties do. A known gap: a current image can still hold such a name (as V7's
//! `geo.handle` could). Export checks that every source it writes (specs included) reads back
//! the same, so it refuses one up front with `export.unprintable` instead of writing a tree whose
//! import fails with `resolve.private`; the name can't be exported until it is renamed.

use std::collections::BTreeSet;

use alang_syntax::{
    Diagnostic, Sexpr, is_hole_token, last_segment, namespace_of, read_all, segments,
};
use rusqlite::Connection;

use crate::db::{
    DbResult, HOLES_SINCE, KEYWORDS_SINCE, Kind, LETREC_SINCE, OLDER_ALANG_HINT, name_source,
    names, user_version,
};
use crate::libs::{all_libs, relative, under};
use crate::props::spec_target;
use crate::resolve::visible;

/// The keywords added since images may have been written, each with the first image format
/// written since it became one: Y1's, then LR1's.
pub(crate) const LATE_KEYWORDS: &[(&str, i64)] = &[
    ("do", KEYWORDS_SINCE),
    ("cond", KEYWORDS_SINCE),
    ("else", KEYWORDS_SINCE),
    ("->>", KEYWORDS_SINCE),
    ("letrec", LETREC_SINCE),
];

/// The late keywords an image of format `version` may use as names: those reserved since, in
/// `LATE_KEYWORDS` order.
fn late_since(version: i64) -> Vec<&'static str> {
    LATE_KEYWORDS
        .iter()
        .filter(|(_, since)| *since > version)
        .map(|(w, _)| *w)
        .collect()
}

/// The words of `keywords` among `syms` (a source's `symbols`), each once, in `keywords` order.
/// A symbol is one when it is the keyword, or when it is under one of `mounts` and is the
/// keyword relative to it (its library's bundle writes it so).
fn late_words(keywords: &[&'static str], syms: &[&str], mounts: &[&str]) -> Vec<&'static str> {
    let mut found = vec![false; keywords.len()];
    for n in syms {
        let spellings = std::iter::once(*n).chain(mounts.iter().filter_map(|m| relative(m, n)));
        for w in spellings {
            if let Some(i) = keywords.iter().position(|k| *k == w) {
                found[i] = true;
            }
        }
    }
    keywords
        .iter()
        .zip(found)
        .filter_map(|(k, f)| f.then_some(*k))
        .collect()
}

/// The symbols of `syms` that start with `?`, as written (or relative to one of `mounts`, as its
/// library's bundle writes them), sorted and each once: below `HOLES_SINCE` each would re-read
/// as a typed hole (TH1). A namespaced name whose last segment starts with `?` (`geo.?q`) is
/// one too, in full: `view` would print it short in its namespace.
fn hole_words<'a>(syms: &[&'a str], mounts: &[&str]) -> Vec<&'a str> {
    let mut out: Vec<&str> = syms
        .iter()
        .filter_map(|n| {
            if is_hole_token(last_segment(n)) && !is_hole_token(n) {
                return Some(*n);
            }
            std::iter::once(*n)
                .chain(mounts.iter().filter_map(|m| relative(m, n)))
                .find(|w| is_hole_token(w))
        })
        .collect();
    out.sort_unstable();
    out.dedup();
    out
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

/// Every symbol in `forms`.
fn symbols(forms: &[Sexpr]) -> Vec<&str> {
    let mut out = Vec::new();
    let mut work: Vec<&Sexpr> = forms.iter().collect();
    while let Some(s) = work.pop() {
        match s {
            Sexpr::Symbol(n) => out.push(n.as_str()),
            Sexpr::List(xs) | Sexpr::Bracket(xs) => work.extend(xs),
            _ => {}
        }
    }
    out
}

/// The word of `keywords` a namespaced `name` ends in (`geo.do`), if any.
fn keyword_tail(keywords: &[&'static str], name: &str) -> Option<&'static str> {
    if segments(name).len() < 2 {
        return None;
    }
    let last = last_segment(name);
    keywords.iter().find(|k| **k == last).copied()
}

/// Every current name, libraries' included, whose stored source uses a late keyword or (below
/// `HOLES_SINCE`) a `?` symbol, or that is printed at the root for a keyword while using its
/// namespace's `internal` names. An image is scanned only for the words reserved since its
/// format (`late_since`): none for an image in the latest such format or later.
fn late_keyword_uses(conn: &Connection) -> DbResult<Vec<Use>> {
    let version = user_version(conn)?;
    let keywords = late_since(version);
    let holes = version < HOLES_SINCE;
    if keywords.is_empty() && !holes {
        return Ok(Vec::new());
    }
    let mounts: Vec<String> = all_libs(conn)?.into_iter().map(|l| l.mount).collect();
    let mut sources = Vec::new();
    for kind in Kind::ALL {
        for (name, _) in names(conn, kind)? {
            if let Some(src) = name_source(conn, kind, &name)? {
                sources.push((kind, name, src));
            }
        }
    }
    // The library names that their bundles write as a bare keyword (`lib.geo.do` in `lib.geo`).
    // Their users outside the library are listed too: removing the library breaks them.
    let bare: BTreeSet<&str> = sources
        .iter()
        .map(|(_, n, _)| n.as_str())
        .filter(|n| {
            mounts
                .iter()
                .filter_map(|m| relative(m, n))
                .any(|r| keywords.contains(&r) || (holes && is_hole_token(r)))
        })
        .collect();
    let mut out = Vec::new();
    for (kind, name, src) in &sources {
        // A source this reader can't read fails the import with its own error.
        let Ok(forms) = read_all(src) else { continue };
        // The mounts whose bundles hold this name (a nested library's parents' too). `all_libs`
        // orders them by mount, so an outer mount comes before the ones nested in it: `first`
        // is the library the user installed, `last` the bundle that writes this name.
        let within: Vec<&str> = mounts
            .iter()
            .map(String::as_str)
            .filter(|m| under(m, name))
            .collect();
        let syms = symbols(&forms);
        let mut uses: Vec<String> = late_words(&keywords, &syms, &within)
            .iter()
            .map(|w| format!("`{w}`"))
            .collect();
        if within.is_empty() {
            let mut called: Vec<&str> = syms.iter().copied().filter(|s| bare.contains(s)).collect();
            called.sort_unstable();
            called.dedup();
            uses.extend(called.iter().map(|c| format!("`{c}`")));
        }
        let mut parts = Vec::new();
        if !uses.is_empty() {
            parts.push(format!("uses {}", uses.join(", ")));
        }
        let hole_uses = if holes {
            hole_words(&syms, &within)
        } else {
            Vec::new()
        };
        if !hole_uses.is_empty() {
            let list: Vec<String> = hole_uses.iter().map(|w| format!("`{w}`")).collect();
            parts.push(format!(
                "uses {}, which {} now {}",
                list.join(", "),
                if list.len() == 1 { "is" } else { "are" },
                if list.len() == 1 {
                    "a typed hole"
                } else {
                    "typed holes"
                }
            ));
        }
        // A name its bundle (or the image's export) writes as `geo.do` is printed at the root,
        // whose code can't use `geo.internal.…`: the import would fail with `resolve.private`.
        let home = within.last().copied();
        let written = |s: &'_ str| -> Option<String> {
            match home {
                Some(m) => relative(m, s).map(str::to_string),
                None => Some(s.to_string()),
            }
        };
        // A spec row (`geo.do/p`) is printed under its target's name.
        let printed_as = match kind {
            Kind::Spec => spec_target(name),
            _ => name.as_str(),
        };
        let tail = written(printed_as).and_then(|w| keyword_tail(&keywords, &w));
        // An effect is printed at the root too when one of its operations (in its namespace)
        // ends in a keyword: `fx.do` of `fx.E`.
        let op = (*kind == Kind::Effect)
            .then(|| {
                syms.iter().copied().find(|s| {
                    namespace_of(s) == namespace_of(name)
                        && written(s).is_some_and(|w| keyword_tail(&keywords, &w).is_some())
                })
            })
            .flatten();
        let internal = || {
            syms.iter()
                .any(|s| written(s).is_some_and(|w| !visible(&w, "")))
        };
        match (tail, op) {
            (Some(k), _) if internal() => {
                parts.push(format!("ends in `{k}` and uses internal names"))
            }
            (None, Some(o)) if internal() => {
                parts.push(format!("has the operation `{o}` and uses internal names"))
            }
            _ => {}
        }
        if parts.is_empty() {
            continue;
        }
        // As `refuse_late_builtins` names them.
        let what = match kind {
            Kind::Data => "type",
            k => k.as_str(),
        };
        out.push(Use {
            what: format!("{what} `{name}` ({})", parts.join("; ")),
            library: within.first().map(|m| m.to_string()),
        });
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
            format!("{upgrade}; {OLDER_ALANG_HINT}")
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
        late_words(&late_since(0), &symbols(&read_all(src).unwrap()), &[])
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
        let syms = symbols(&forms);
        let all = late_since(0);
        assert_eq!(late_words(&all, &syms, &["lib.geo"]), ["do"]);
        assert!(late_words(&all, &syms, &[]).is_empty());
    }

    #[test]
    fn an_image_is_scanned_only_for_the_words_reserved_since_its_format() {
        assert_eq!(late_since(0), ["do", "cond", "else", "->>", "letrec"]);
        assert_eq!(late_since(KEYWORDS_SINCE - 1), late_since(0));
        assert_eq!(late_since(KEYWORDS_SINCE), ["letrec"]);
        assert_eq!(late_since(LETREC_SINCE - 1), ["letrec"]);
        assert!(late_since(LETREC_SINCE).is_empty());
        assert!(late_since(crate::IMAGE_VERSION).is_empty());
    }

    #[test]
    fn symbols_starting_with_a_question_mark_are_hole_uses() {
        let forms = read_all("(def w (fn (?x) (f ?q \"?s\" sorted? lib.geo.?r geo.?t)))").unwrap();
        let syms = symbols(&forms);
        assert_eq!(hole_words(&syms, &[]), ["?q", "?x", "geo.?t", "lib.geo.?r"]);
    }

    #[test]
    fn letrec_is_a_late_keyword_and_found_after_the_y1_ones() {
        assert_eq!(
            words("(def w (fn (letrec) (do letrec)))\n(def geo.letrec 1)"),
            ["do", "letrec"]
        );
    }
}
