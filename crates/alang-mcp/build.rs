//! Lists every file under `std/` into `$OUT_DIR/std_files.rs` as `(relative path, contents)`
//! pairs, so `stdlib.rs` embeds the generated bundle without a hand-kept table.

use std::path::Path;

fn walk(dir: &Path, rel: &str, out: &mut Vec<String>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read {}: {e}", dir.display()))
        .map(|e| e.unwrap())
        .collect();
    entries.sort_by_key(|e| e.file_name());
    for e in entries {
        let name = e.file_name().to_string_lossy().into_owned();
        if name.starts_with('.') && name != ".alang-export" {
            continue;
        }
        let r = if rel.is_empty() {
            name
        } else {
            format!("{rel}/{name}")
        };
        if e.path().is_dir() {
            walk(&e.path(), &r, out);
        } else {
            out.push(r);
        }
    }
}

fn main() {
    let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    let root = Path::new(&manifest).join("std");
    // On a directory, cargo scans every file nested under it for changes.
    println!("cargo:rerun-if-changed=std");
    let mut files = Vec::new();
    walk(&root, "", &mut files);
    let mut src = String::from("&[\n");
    for f in &files {
        src.push_str(&format!(
            "    ({f:?}, include_str!(concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/std/\", {f:?}))),\n"
        ));
    }
    src.push(']');
    let out = Path::new(&std::env::var("OUT_DIR").unwrap()).join("std_files.rs");
    std::fs::write(out, src).unwrap();
}
