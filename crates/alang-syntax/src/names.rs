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

/// Splits a namespaced name at its last `.`; `None` for an atomic name.
fn split_last(name: &str) -> Option<(&str, &str)> {
    let (ns, last) = name.rsplit_once('.')?;
    (!last.is_empty() && ns.split('.').all(|p| !p.is_empty())).then_some((ns, last))
}

/// The last segment: `std.list.Cons` → `Cons`.
pub fn last_segment(name: &str) -> &str {
    split_last(name).map_or(name, |(_, last)| last)
}

/// Everything before the last segment: `std.list.Cons` → `std.list`; `""` for an atomic name.
pub fn namespace_of(name: &str) -> &str {
    split_last(name).map_or("", |(ns, _)| ns)
}

/// `name` in the namespace `ns` (`""` is the root).
pub fn qualify(ns: &str, name: &str) -> String {
    if ns.is_empty() {
        name.to_string()
    } else {
        format!("{ns}.{name}")
    }
}

/// A name under a library's own dependencies (`lib.a.lib.…`), which suffix search skips.
pub fn transitive(name: &str) -> bool {
    let s = segments(name);
    s.len() >= 4 && s[0] == "lib" && s[2] == "lib"
}

/// The namespace that owns an `internal` name: everything before the first `internal` segment
/// of its namespace. A last segment `internal` doesn't count: `m.internal` is a public name.
pub fn owner(name: &str) -> Option<String> {
    let s = segments(name);
    let i = s[..s.len() - 1].iter().position(|x| *x == "internal")?;
    Some(s[..i].join("."))
}

/// Whether code in namespace `ns` may use `name` (the store's resolver; `internal` names are
/// private to their owner's namespace and below).
pub fn visible(name: &str, ns: &str) -> bool {
    match owner(name) {
        None => true,
        Some(o) => o.is_empty() || ns == o || ns.starts_with(&format!("{o}.")),
    }
}
