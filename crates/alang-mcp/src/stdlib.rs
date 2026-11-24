//! The std library bundle embedded in this binary (namespaces spec §5.7). N3 fills it in; for
//! now it is a skeleton. Every file under `std/` must be listed in `FILES` (a test checks).

use std::path::Path;

use alang_store::{Bundle, Kind, Manifest, Source};
use alang_syntax::Diagnostic;

/// (kind, name relative to the library, text) of every source file.
const FILES: &[(Kind, &str, &str)] = &[(
    Kind::Term,
    "version",
    include_str!("../std/terms/version.al"),
)];
const MANIFEST: &str = include_str!("../std/lib.toml");

/// What `bundle_arg` takes for the embedded std, and the source its `libs` row records.
pub const BUILTIN: &str = "builtin";

/// The embedded std bundle. Panics only if the embedded files are malformed, which the tests
/// rule out.
pub fn std_bundle() -> Bundle {
    Bundle {
        manifest: Manifest::parse(MANIFEST).expect("the embedded lib.toml parses"),
        sources: FILES
            .iter()
            .map(|(kind, name, text)| Source {
                kind: *kind,
                name: name.to_string(),
                // `read_bundle` takes the file's trailing newline off; so does this.
                source: text.strip_suffix('\n').unwrap_or(text).to_string(),
            })
            .collect(),
        notes: Vec::new(),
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
