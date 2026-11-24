//! Codebases as text trees, for git: one canonical source file per name (`alang export` /
//! `alang import`).

/// The file extension of an exported source file.
const EXT: &str = ".al";

fn encode_component(s: &str) -> String {
    let mut out = String::new();
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

fn decode_component(s: &str) -> Result<String, String> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let hex = s
                .get(i + 1..i + 3)
                .ok_or_else(|| format!("truncated escape in `{s}`"))?;
            let b = u8::from_str_radix(hex, 16).map_err(|_| format!("bad escape in `{s}`"))?;
            out.push(b);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).map_err(|_| format!("`{s}` does not decode to UTF-8"))
}

/// The path components (relative to `types/` or `terms/`) for `name`.
pub fn name_to_rel(name: &str) -> Vec<String> {
    let mut parts: Vec<String> = if name.split('.').all(|s| !s.is_empty()) {
        name.split('.').map(encode_component).collect()
    } else {
        vec![encode_component(name)]
    };
    if let Some(last) = parts.last_mut() {
        last.push_str(EXT);
    }
    parts
}

/// The name for a relative path, which must be exactly `name_to_rel` of that name.
pub fn rel_to_name(parts: &[&str]) -> Result<String, String> {
    let shown = parts.join("/");
    let Some((last, dirs)) = parts.split_last() else {
        return Err("empty path".into());
    };
    let Some(stem) = last.strip_suffix(EXT) else {
        return Err(format!("`{shown}` does not end in `{EXT}`"));
    };
    let mut segments = Vec::new();
    for c in dirs.iter().copied().chain([stem]) {
        segments.push(decode_component(c)?);
    }
    let name = segments.join(".");
    if name.is_empty() || name_to_rel(&name) != parts {
        return Err(format!("`{shown}` is not the canonical path of a name"));
    }
    Ok(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rel(name: &str) -> String {
        name_to_rel(name).join("/")
    }

    #[test]
    fn names_map_to_paths() {
        assert_eq!(rel("main"), "main.al");
        assert_eq!(rel("list.length"), "list/length.al");
        assert_eq!(rel("to-list"), "to-list.al");
        assert_eq!(rel("<="), "%3C%3D.al");
        assert_eq!(rel("a..b"), "a%2E%2Eb.al");
        assert_eq!(rel("."), "%2E.al");
        assert_eq!(rel("100%"), "100%25.al");
        assert_eq!(rel("é"), "%C3%A9.al");
        assert_eq!(rel("List"), "List.al");
    }

    #[test]
    fn paths_map_back_to_names() {
        for name in ["main", "list.length", "to-list", "<=", "a..b", ".", "100%", "é", "List"] {
            let parts = name_to_rel(name);
            let parts: Vec<&str> = parts.iter().map(String::as_str).collect();
            assert_eq!(rel_to_name(&parts).as_deref(), Ok(name), "{name}");
        }
    }

    #[test]
    fn non_canonical_paths_are_rejected() {
        for parts in [
            &["main"][..],    // no .al
            &["a%2Eb.al"],    // should have been a/b.al
            &["%6Dain.al"],   // `m` needn't be encoded
            &["%3c.al"],      // lowercase hex
            &["%3.al"],       // truncated escape
            &["%FF.al"],      // not UTF-8
            &["a", "%2E.al"], // a dotted segment under a directory
            &[".al"],         // empty name
        ] {
            assert!(rel_to_name(parts).is_err(), "{parts:?}");
        }
    }
}
