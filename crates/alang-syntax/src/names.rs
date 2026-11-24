//! Hierarchical names: `std.list.map` is the name `map` in the namespace `std.list`. A name
//! with an empty segment (`+.`, `a..b`) is atomic, as export paths treat it.

/// The `.`-separated segments of `name`, or just `name` when any segment would be empty.
pub fn segments(name: &str) -> Vec<&str> {
    let parts: Vec<&str> = name.split('.').collect();
    if parts.len() > 1 && parts.iter().all(|p| !p.is_empty()) {
        parts
    } else {
        vec![name]
    }
}

/// The last segment: `std.list.Cons` → `Cons`.
pub fn last_segment(name: &str) -> &str {
    segments(name).last().copied().unwrap_or(name)
}

/// Everything before the last segment: `std.list.Cons` → `std.list`; `""` for an atomic name.
pub fn namespace_of(name: &str) -> &str {
    let segs = segments(name);
    if segs.len() == 1 {
        ""
    } else {
        &name[..name.len() - segs[segs.len() - 1].len() - 1]
    }
}

/// `name` in the namespace `ns` (`""` is the root).
pub fn qualify(ns: &str, name: &str) -> String {
    if ns.is_empty() {
        name.to_string()
    } else {
        format!("{ns}.{name}")
    }
}
