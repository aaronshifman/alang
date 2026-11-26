//! Rendering a fault's trace with source maps (debugger spec §2, "Faults gain a location").

use std::collections::HashMap;
use std::fmt::Write;

use alang_store::{Codebase, HDef, Hash, SourceMap};
use alang_syntax::AstPath;

use crate::budget::{Fault, Site};
use crate::machine::TRACE_INNER;

/// The innermost located path and the `backtrace:` text of `f`. `entry`: the evaluated
/// expression's source and HIR, for frames of the entry (`None`: they print `in expr`).
/// `(None, None)` for an empty trace.
pub fn locate(
    cb: &Codebase,
    entry: Option<(&str, &HDef)>,
    f: &Fault,
) -> (Option<AstPath>, Option<String>) {
    if f.trace.is_empty() {
        return (None, None);
    }
    // One map per member (and one for the entry), built on first use; why, when it can't be.
    let mut maps: HashMap<Option<(Hash, u32)>, Result<SourceMap, String>> = HashMap::new();
    let mut path = None;
    let lines = trace_lines(f, |i, site| {
        let map = maps
            .entry(site.member)
            .or_insert_with(|| build(cb, entry, site));
        match map {
            Ok(m) if (site.node as usize) < m.len() => {
                if i == 0 {
                    path = Some(m.path(site.node));
                }
                m.location(site.node)
            }
            Ok(_) => format!("in {}", name(cb, site)),
            Err(why) if why.is_empty() => format!("in {}", name(cb, site)),
            Err(why) => format!("in {} (no source map: {why})", name(cb, site)),
        }
    });
    let mut text = String::from("backtrace:");
    for line in lines {
        let _ = write!(text, "\n  {line}");
    }
    (path, Some(text))
}

/// A line for each site of `f.trace` (`line(i, site)`), with `… N more frames` where the
/// elided sites were.
pub(crate) fn trace_lines(f: &Fault, mut line: impl FnMut(usize, &Site) -> String) -> Vec<String> {
    let mut lines = Vec::with_capacity(f.trace.len() + 1);
    for (i, site) in f.trace.iter().enumerate() {
        if i == TRACE_INNER && f.elided > 0 {
            lines.push(format!("… {} more frames", f.elided));
        }
        lines.push(line(i, site));
    }
    lines
}

/// The map `site` is numbered in, or why there is none. A frame of the entry with no entry
/// source given has none, and says nothing more.
fn build(cb: &Codebase, entry: Option<(&str, &HDef)>, site: &Site) -> Result<SourceMap, String> {
    let r = match (site.member, entry) {
        (Some((h, idx)), _) => cb.source_map(&h, idx),
        (None, Some((src, def))) => SourceMap::for_expr(src, def, cb),
        (None, None) => return Err(String::new()),
    };
    r.map_err(|d| d.message)
}

/// A frame's name when its member has no map: the member's current name, or `expr`.
fn name(cb: &Codebase, site: &Site) -> String {
    match site.member {
        Some((h, idx)) => cb
            .term_name(&h, idx)
            .unwrap_or_else(|_| format!("#{}", h.short())),
        None => "expr".into(),
    }
}
