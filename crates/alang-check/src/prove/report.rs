//! Reporting: a property's inputs as text, and where a mismatch's SMT was saved (A18).

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use alang_smt::{Query, Sexp};
use alang_store::{Codebase, PropInfo};

use super::ProveConfig;
use super::names::param_names;

/// Where a mismatch's query is saved (A18).
const DUMP_ENV: &str = "ALANG_SMT_DUMP";

/// `p`'s inputs `args` (alang source) as `name = value, …` (A18), or `no inputs`.
pub(crate) fn inputs_text(cb: &Codebase, p: &PropInfo, args: &[String]) -> String {
    if args.is_empty() {
        return "no inputs".into();
    }
    param_names(cb, p, args.len())
        .iter()
        .zip(args)
        .map(|(n, v)| format!("{n} = {v}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The end of a mismatch message (A18): where query `q` and its model `values` were saved,
/// when a dump directory is set (`cfg.dump`, else `ALANG_SMT_DUMP`), or how to save them.
/// `what`, which heads the saved file, says what went wrong.
pub(crate) fn dump_suffix(
    cfg: &ProveConfig,
    property: &str,
    what: &str,
    q: &Query,
    values: &[Sexp],
) -> String {
    let dir = cfg.dump.clone().or_else(|| {
        std::env::var_os(DUMP_ENV)
            .filter(|d| !d.is_empty())
            .map(PathBuf::from)
    });
    match dir {
        Some(dir) => match dump(&dir, property, what, q, values) {
            Ok(path) => format!("; SMT saved to {}", path.display()),
            Err(e) => format!("; the SMT could not be saved in {}: {e}", dir.display()),
        },
        None => "; set ALANG_SMT_DUMP=DIR to save it".into(),
    }
}

/// Writes `q`'s full script, ready to run, and the model (as `;` comments) to
/// `DIR/<property with / and . as _>-<unix ms>.smt2` (A18).
fn dump(
    dir: &Path,
    property: &str,
    what: &str,
    q: &Query,
    values: &[Sexp],
) -> std::io::Result<PathBuf> {
    std::fs::create_dir_all(dir)?;
    let ms = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_millis());
    let path = dir.join(format!("{}-{ms}.smt2", property.replace(['/', '.'], "_")));
    let mut text = format!("; {property}: {what} (check.smt_mismatch)\n{}", q.script);
    text.push_str("(check-sat)\n");
    if !q.values.is_empty() {
        let _ = writeln!(text, "(get-value ({}))", q.values.join(" "));
    }
    text.push_str("; the model:\n");
    for (x, v) in q.values.iter().zip(values) {
        let _ = writeln!(text, "; {x} = {}", v.to_string().replace('\n', "\n; "));
    }
    std::fs::write(&path, text)?;
    Ok(path)
}
