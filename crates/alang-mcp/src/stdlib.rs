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

    #[test]
    fn builtin_names_the_embedded_bundle() {
        let (b, source) = bundle_arg("builtin", Path::new("/nowhere")).unwrap();
        assert_eq!((b, source.as_str()), (std_bundle(), "builtin"));
        let ds = bundle_arg("no-such-dir", Path::new("/nowhere")).unwrap_err();
        assert_eq!(ds[0].code, "lib.bad_bundle");
    }
}
