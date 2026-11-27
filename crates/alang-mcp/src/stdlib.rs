//! The std library bundle embedded in this binary (namespaces spec §5.7). `std/` is generated
//! from the sources in `std-src/` by `tests/std.rs` (`ALANG_STD_REGEN=1`); never edit `std/` by
//! hand. The one hand-edited field is `version` in `std/lib.toml`, which `tests/std.rs` packs
//! with. `build.rs` lists every file under `std/` for embedding.

use std::path::Path;

use alang_store::{Bundle, Kind, Manifest, NoteSet, Source};
use alang_syntax::Diagnostic;

use crate::tree;

/// Every file of the generated bundle under `std/`, as (path relative to `std/`, contents).
const FILES: &[(&str, &str)] = include!(concat!(env!("OUT_DIR"), "/std_files.rs"));

/// What `bundle_arg` takes for the embedded std, and the source its `libs` row records.
pub const BUILTIN: &str = "builtin";

/// The kind whose directory (`tree::kind_dir`) is `dir`.
fn kind_of_dir(dir: &str) -> Option<Kind> {
    Kind::ALL.into_iter().find(|k| tree::kind_dir(*k) == dir)
}

/// The embedded std bundle, read as `tree::read_bundle` reads the `std/` directory. Panics only
/// if the embedded files are malformed, which the tests rule out.
pub fn std_bundle() -> Bundle {
    let mut manifest = None;
    let mut sources = Vec::new();
    let mut notes = Vec::new();
    for (path, text) in FILES {
        let parts: Vec<&str> = path.split('/').collect();
        match parts.as_slice() {
            [tree::MARKER] => {}
            [tree::MANIFEST] => {
                let m = Manifest::parse(&text.replace("\r\n", "\n"));
                manifest = Some(m.expect("the embedded lib.toml parses"));
            }
            [tree::DOCS, dir, rest @ ..] => {
                let kind = kind_of_dir(dir).unwrap_or_else(|| panic!("std/{path}: unknown kind"));
                let name =
                    tree::doc_rel_to_name(rest).unwrap_or_else(|e| panic!("std/{path}: {e}"));
                let notes_of = tree::parse_notes(&text.replace("\r\n", "\n"))
                    .unwrap_or_else(|e| panic!("std/{path}: {e}"));
                notes.push(NoteSet {
                    kind,
                    name,
                    notes: notes_of,
                });
            }
            [dir, rest @ ..] => {
                let Some(kind) = kind_of_dir(dir) else {
                    panic!("std/{path} is not part of a bundle")
                };
                let name = tree::rel_to_name(rest).unwrap_or_else(|e| panic!("std/{path}: {e}"));
                // `read_bundle` takes the file's trailing newline off; so does this.
                let source = match text.strip_suffix('\n') {
                    Some(t) => t.strip_suffix('\r').unwrap_or(t),
                    None => text,
                };
                sources.push(Source {
                    kind,
                    name,
                    source: source.to_string(),
                });
            }
            [] => unreachable!("`split` yields at least one part"),
        }
    }
    // Sorted as `read_tree` and `read_notes` sort them.
    sources.sort_by(|a, b| (a.kind, &a.name).cmp(&(b.kind, &b.name)));
    notes.sort_by(|a, b| (a.kind, &a.name).cmp(&(b.kind, &b.name)));
    Bundle {
        manifest: manifest.expect("std/lib.toml is embedded"),
        sources,
        notes,
        deps: Vec::new(),
    }
}

/// The bundle a `lib_install` or `lib_upgrade` argument names, and the source its `libs` row
/// records: the embedded std for `builtin`, else a bundle directory relative to `base`, recorded
/// as an absolute path.
pub fn bundle_arg(arg: &str, base: &Path) -> Result<(Bundle, String), Vec<Diagnostic>> {
    if arg == BUILTIN {
        return Ok((std_bundle(), BUILTIN.into()));
    }
    let dir = std::path::absolute(base.join(arg)).map_err(|e| {
        vec![Diagnostic::new(
            "lib.bad_bundle",
            format!("cannot resolve `{arg}`: {e}"),
        )]
    })?;
    let b = crate::tree::read_bundle(&dir)?;
    Ok((b, dir.to_string_lossy().into_owned()))
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;

    #[test]
    fn the_embedded_bundle_matches_the_directory() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
        assert_eq!(crate::tree::read_bundle(&dir).unwrap(), std_bundle());
    }

    #[test]
    fn the_marker_is_the_export_marker() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("std");
        assert_eq!(
            std::fs::read_to_string(dir.join(".alang-export")).unwrap(),
            crate::tree::MARKER_TEXT
        );
    }

    #[test]
    fn the_std_bundle_installs_and_verifies() {
        let mut c = alang_store::Codebase::open_in_memory().unwrap();
        c.install(&std_bundle(), None, BUILTIN).unwrap();
        let libs = c.libs().unwrap();
        assert_eq!(libs.len(), 1);
        assert_eq!(libs[0].mount, "lib.std");
        assert_eq!(libs[0].source, "builtin");
        assert_eq!(c.view("lib.std.version").unwrap().item.type_text, "String");
        // Upgrading to the same embedded version is a no-op.
        let u = c.upgrade("lib.std", &std_bundle(), BUILTIN, false).unwrap();
        assert_eq!(u, alang_store::Upgrade::default());
    }

    /// std will install once B1's built-ins are all in `BUILTINS`: no std name ends in one, which
    /// `resolve::reserved` would refuse on install. This test is redundant once B1 is finished:
    /// then `the_std_bundle_installs_and_verifies` checks the same thing directly.
    #[test]
    fn no_std_name_ends_in_a_b1_builtin() {
        let mut c = alang_store::Codebase::open_in_memory().unwrap();
        c.install(&std_bundle(), None, BUILTIN).unwrap();
        assert_eq!(c.late_builtin_clashes().unwrap(), Vec::<String>::new());
    }

    use alang_types::{Labels, Ty, ULabel};

    /// A row's builtin labels, user labels and tail (`RowGen` index).
    fn split(r: &Ty) -> (Labels, &[ULabel], Option<u32>) {
        let (labels, user, tail) = match r {
            Ty::Row(l, u, t) => (*l, u.as_slice(), t.as_deref()),
            t => (Labels::EMPTY, &[][..], Some(t)),
        };
        match tail {
            Some(Ty::RowGen(i)) => (labels, user, Some(*i)),
            None => (labels, user, None),
            Some(other) => panic!("not a row tail: {other:?}"),
        }
    }

    /// Whether a type argument is a data type's row argument.
    fn is_row_arg(t: &Ty) -> bool {
        matches!(t, Ty::Row(..) | Ty::RowGen(_))
    }

    /// Whether display printing flattens across the row `e` of an arrow returning `next`: the
    /// same tail as `next`'s row, and no label it lacks, builtin or user (the printer's rule,
    /// restated).
    fn flattens(e: &Ty, next: &Ty) -> bool {
        let Ty::Fun(_, next_e, _) = next else {
            return false;
        };
        let ((l, u, t), (nl, nu, nt)) = (split(e), split(next_e));
        t.is_some() && t == nt && nl.contains(l) && u.iter().all(|x| nu.contains(x))
    }

    /// How often each row tail occurs in `t`, rows display printing flattens across apart.
    fn tails(t: &Ty, out: &mut HashMap<u32, usize>) {
        match t {
            Ty::Con(_, xs) => xs.iter().for_each(|x| {
                if is_row_arg(x) {
                    row_tails(x, out);
                } else {
                    tails(x, out);
                }
            }),
            Ty::Fun(a, e, r) => {
                tails(a, out);
                if !flattens(e, r) {
                    row_tails(e, out);
                }
                tails(r, out);
            }
            _ => {}
        }
    }

    /// A row's tail, and the tails in its user labels' arguments.
    fn row_tails(e: &Ty, out: &mut HashMap<u32, usize>) {
        let (_, user, tail) = split(e);
        for x in user.iter().flat_map(|u| &u.args) {
            tails(x, out);
        }
        if let Some(i) = tail {
            *out.entry(i).or_default() += 1;
        }
    }

    /// Whether the scheme type `t` and `back` (read back from `t`'s display text) are the same
    /// type: the same shape and labels, with their variables in one-to-one correspondence. A row
    /// variable that occurs once (counting as `tails` does) means no more than its labels. A
    /// hole in `back` (a row of no labels whose variable occurs once) stands only where display
    /// leaves a row out: a row with no labels and no shown variable, or one it flattens across.
    struct Same {
        counts: (HashMap<u32, usize>, HashMap<u32, usize>),
        gens: HashMap<u32, u32>,
        rows: HashMap<u32, u32>,
    }

    impl Same {
        fn new(t: &Ty, back: &Ty) -> Same {
            let mut counts = (HashMap::new(), HashMap::new());
            tails(t, &mut counts.0);
            tails(back, &mut counts.1);
            Same {
                counts,
                gens: HashMap::new(),
                rows: HashMap::new(),
            }
        }

        /// `from` and `to` correspond (both ways) in `map`.
        fn pair(map: &mut HashMap<u32, u32>, from: u32, to: u32) -> bool {
            if map.values().any(|v| *v == to) && map.get(&from) != Some(&to) {
                return false;
            }
            *map.entry(from).or_insert(to) == to
        }

        fn ty(&mut self, t: &Ty, b: &Ty) -> bool {
            match (t, b) {
                (Ty::Gen(i), Ty::Gen(j)) => Self::pair(&mut self.gens, *i, *j),
                (Ty::Con(n, xs), Ty::Con(m, ys)) => {
                    n == m
                        && xs.len() == ys.len()
                        && xs.iter().zip(ys).all(|(x, y)| {
                            if is_row_arg(x) {
                                self.row(x, y, false)
                            } else {
                                self.ty(x, y)
                            }
                        })
                }
                (Ty::Fun(a, e, r), Ty::Fun(a2, e2, r2)) => {
                    self.ty(a, a2) && self.row(e, e2, flattens(e, r)) && self.ty(r, r2)
                }
                _ => false,
            }
        }

        /// The same user labels by name, with corresponding arguments.
        fn user_labels(&mut self, u: &[ULabel], u2: &[ULabel]) -> bool {
            let sorted = |u: &[ULabel]| {
                let mut v: Vec<ULabel> = u.to_vec();
                v.sort_by(|a, b| a.name.cmp(&b.name));
                v
            };
            let (u, u2) = (sorted(u), sorted(u2));
            u.len() == u2.len()
                && u.iter().zip(&u2).all(|(x, y)| {
                    x.name == y.name
                        && x.args.len() == y.args.len()
                        && x.args.iter().zip(&y.args).all(|(a, b)| self.ty(a, b))
                })
        }

        /// A tail that occurs more than once, or none.
        fn shown(tail: Option<u32>, counts: &HashMap<u32, usize>) -> Option<u32> {
            tail.filter(|i| counts.get(i).is_some_and(|c| *c > 1))
        }

        fn row(&mut self, e: &Ty, b: &Ty, flattened: bool) -> bool {
            let (l, u, t) = split(e);
            let (l2, u2, t2) = split(b);
            let t = if flattened {
                t
            } else {
                Self::shown(t, &self.counts.0)
            };
            let hole = l2.is_empty()
                && u2.is_empty()
                && t2.is_some()
                && Self::shown(t2, &self.counts.1).is_none();
            if hole && (flattened || (l.is_empty() && u.is_empty() && t.is_none())) {
                return true;
            }
            let t2 = Self::shown(t2, &self.counts.1);
            l == l2
                && self.user_labels(u, u2)
                && match (t, t2) {
                    (None, None) => true,
                    (Some(i), Some(j)) => Self::pair(&mut self.rows, i, j),
                    _ => false,
                }
        }
    }

    /// Every std signature, as `view` and `ls` print it, and a few that exercise the
    /// multi-argument form, read back through the parser as the same type and print the same
    /// again. Callbacks called with every argument print in the multi-argument form.
    #[test]
    fn std_signatures_round_trip_through_the_parser() {
        use alang_syntax::{AstPath, parse_type};
        use alang_types::{annotation_scheme, type_text};
        let mut c = alang_store::Codebase::open_in_memory().unwrap();
        c.install(&std_bundle(), None, BUILTIN).unwrap();
        let mine = [
            ("loud", "(fn (f) (let ((u (println \"x\"))) (f 1 2)))"),
            ("thrice", "(fn (f) (f 1 2 3))"),
            ("chain", "(fn (f) (+ (f 1 2) ((f 3) 4)))"),
            (
                "later",
                "(fn (x) (let ((u (println \"x\"))) (fn (y) (+ x y))))",
            ),
            (
                "apart",
                ": (forall (e1 e2) (-> (-> Int (! e1 (-> Int (! e2 Int)))) (! e1 (-> Int (! e2 Int))))) (fn (f) (f 1))",
            ),
            (
                "h",
                ": (forall (e) (-> (-> Int Int (! [exn | e] Int)) (! [exn | e] Int))) (fn (f) (f 1 2))",
            ),
        ];
        for (n, body) in mine {
            c.define(&format!("(def {n} {body})")).unwrap();
        }
        let env = c.env().unwrap();
        let mut n = 0;
        let names = env
            .globals
            .iter()
            .filter(|(n, _)| n.starts_with("lib.std.") || mine.iter().any(|(m, _)| m == n));
        for (name, scheme) in names {
            let text = type_text(&scheme.to_surface());
            let back = annotation_scheme(&env, &parse_type(&text).unwrap(), &AstPath::root("t"))
                .unwrap_or_else(|d| panic!("{name}: {text}: {d:?}"));
            assert_eq!(type_text(&back.to_surface()), text, "{name}");
            assert!(
                Same::new(&scheme.ty, &back.ty).ty(&scheme.ty, &back.ty),
                "{name}: {text}\n{:?}\n{:?}",
                scheme.ty,
                back.ty
            );
            n += 1;
        }
        assert!(n > 150, "{n}");
        let shown = |n: &str| type_text(&env.globals[n].to_surface());
        assert_eq!(
            shown("lib.std.list.fold"),
            "(forall (a b e) (-> (-> a b (! e a)) a (lib.std.list.List b) (! e a)))"
        );
        assert_eq!(
            shown("loud"),
            "(forall (a e) (-> (-> Int Int (! [io exn | e] a)) (! [io exn | e] a)))"
        );
        assert_eq!(
            shown("apart"),
            "(forall (e e1) (-> (-> Int (! e (-> Int (! e1 Int)))) (! e (-> Int (! e1 Int)))))"
        );
        assert_eq!(shown("later"), "(-> Int (! [io exn] (-> Int Int)))");
    }

    #[test]
    fn builtin_names_the_embedded_bundle() {
        let (b, source) = bundle_arg("builtin", Path::new("/nowhere")).unwrap();
        assert_eq!((b, source.as_str()), (std_bundle(), "builtin"));
        let ds = bundle_arg("no-such-dir", Path::new("/nowhere")).unwrap_err();
        assert_eq!(ds[0].code, "lib.bad_bundle");
    }
}
