//! Golden tests. Each `tests/golden/*.al` file is a program whose comments state the expected
//! outcome:
//!   `;=> NAME : TYPE`             a definition's canonical type, in source order; a definition
//!                                 with first-order type variables ends with ` first-order(a b)`
//!   `;!! CODE PATH`               an expected diagnostic (order-insensitive)
//! A file uses only one of the two kinds.

use std::fs;
use std::path::Path;

use alang_syntax::parse_program;
use alang_types::{Env, check_program, type_text};

fn expectations(src: &str) -> (Vec<String>, Vec<String>) {
    let mut types = Vec::new();
    let mut errors = Vec::new();
    for line in src.lines().map(str::trim) {
        if let Some(rest) = line.strip_prefix(";=>") {
            types.push(rest.trim().to_string());
        } else if let Some(rest) = line.strip_prefix(";!!") {
            errors.push(rest.trim().to_string());
        }
    }
    errors.sort();
    (types, errors)
}

fn actual(src: &str) -> (Vec<String>, Vec<String>) {
    let forms = match parse_program(src) {
        Ok(f) => f,
        Err(ds) => {
            let mut e: Vec<String> = ds
                .iter()
                .map(|d| format!("{} {}", d.code, d.path.clone().unwrap_or_default()))
                .collect();
            e.sort();
            return (vec![], e);
        }
    };
    match check_program(&Env::new(), &forms) {
        Ok(checked) => {
            let types = checked
                .defs
                .iter()
                .map(|d| {
                    let mut line = format!("{} : {}", d.name, type_text(&d.scheme.to_surface()));
                    let fo: Vec<&str> = d
                        .scheme
                        .vars
                        .iter()
                        .filter(|v| v.first_order)
                        .map(|v| v.name.as_str())
                        .collect();
                    if !fo.is_empty() {
                        line.push_str(&format!(" first-order({})", fo.join(" ")));
                    }
                    line
                })
                .collect();
            (types, vec![])
        }
        Err(ds) => {
            let mut e: Vec<String> = ds
                .iter()
                .map(|d| format!("{} {}", d.code, d.path.clone().unwrap_or_default()))
                .collect();
            e.sort();
            (vec![], e)
        }
    }
}

#[test]
fn golden() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/golden");
    let mut files: Vec<_> = fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "al"))
        .collect();
    files.sort();
    assert!(!files.is_empty(), "no golden files in {}", dir.display());
    let mut failures = Vec::new();
    for f in &files {
        let src = fs::read_to_string(f).unwrap();
        let expected = expectations(&src);
        let got = actual(&src);
        if expected != got {
            failures.push(format!(
                "{}\n  expected types: {:#?}\n  actual types:   {:#?}\n  expected errors: {:#?}\n  actual errors:   {:#?}",
                f.display(),
                expected.0,
                got.0,
                expected.1,
                got.1
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "golden mismatches:\n{}",
        failures.join("\n\n")
    );
}
