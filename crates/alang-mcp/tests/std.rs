//! The std library gate (N3 spec §4–§5; plan docs/superpowers/plans/2026-11-25-alang-std-n3.md).
//!
//! Default: the embedded bundle is exactly what `std-src/` builds; a fresh image installs it;
//! every property passes; every exported pure term has a spec; assumptions and `div` are
//! inventoried; std.char and std.int reach exhaustive evidence.
//!
//! Regenerate `std/` after editing `std-src/` (then re-run without the variable):
//!   ALANG_STD_REGEN=1 cargo test -p alang-mcp --test std bundle_matches_sources
//! Mutation adequacy (slow; `ALANG_STD_ONLY=lib.std.list.` limits it to one prefix):
//!   cargo test --release -p alang-mcp --test std -- --ignored

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::time::Duration;

use alang_check::adequacy::{AdequacyConfig, adequacy};
use alang_check::{CheckConfig, Evidence, Scope, Status, check};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::{Bundle, Codebase, Item, Kind, Manifest};

/// The fixed stamp of every std note, so a rebuild is byte-identical (plan A2).
const CREATED: &str = "2026-11-25T00:00:00Z";

/// Every `(assume-total …)` in std, relative to `lib.std.` (plan A15). Each needs a `total:`
/// note saying why the function terminates.
const ASSUMPTIONS: &[&str] = &[];

/// Exported terms that may keep `div`, relative to `lib.std.`, with the reason (plan A15).
const DIVERGENT: &[(&str, &str)] = &[];

/// Mutants allowed to survive (plan A14): (subject relative to `lib.std.`, mutant path,
/// diff as adequacy prints it, reason).
const SURVIVORS: &[(&str, &str, &str, &str)] = &[];

/// (law, target) pairs, relative to `lib.std.`, whose adequacy is also measured (plan A14).
const LAW_TARGETS: &[(&str, &str)] = &[];

fn dir(sub: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(sub)
}

/// Runs `f` on a thread with the worker's stack: checking needs deep recursion.
fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(alang_mcp::worker::STACK)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap_or_else(|p| std::panic::resume_unwind(p))
}

/// `== NAME` blocks of a `.notes` file (plan A2), names relative to `std.`.
fn parse_notes(file: &Path, text: &str) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = Vec::new();
    for line in text.lines() {
        if let Some(name) = line.strip_prefix("== ") {
            out.push((name.trim().to_string(), String::new()));
        } else if let Some((_, body)) = out.last_mut() {
            body.push_str(line);
            body.push('\n');
        } else if !line.trim().is_empty() {
            panic!("{}: text before the first `== NAME` line", file.display());
        }
    }
    for (_, body) in &mut out {
        *body = body.trim().to_string();
    }
    out
}

/// The bundle `std-src/` builds: every module defined into an empty image (under `std.`), its
/// notes added, packed as `std` with the version in `std/lib.toml`.
fn build_bundle() -> Bundle {
    let src = dir("std-src");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&src)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    files.sort();
    let read = |p: &Path| std::fs::read_to_string(p).unwrap();
    let modules: Vec<String> = files
        .iter()
        .filter(|p| p.extension().is_some_and(|e| e == "al"))
        .map(|p| read(p))
        .collect();
    let mut cb = Codebase::open_in_memory().unwrap();
    let refs: Vec<&str> = modules.iter().map(String::as_str).collect();
    cb.define_batches(&refs)
        .unwrap_or_else(|ds| panic!("std-src does not define: {ds:#?}"));
    for p in files
        .iter()
        .filter(|p| p.extension().is_some_and(|e| e == "notes"))
    {
        for (name, text) in parse_notes(p, &read(p)) {
            cb.note_add(&format!("std.{name}"), &text)
                .unwrap_or_else(|d| panic!("{}: note on `{name}`: {d:?}", p.display()));
        }
    }
    let manifest = Manifest::parse(&read(&dir("std/lib.toml"))).unwrap();
    let mut b = cb
        .pack("std", Some("std"), Some(&manifest.version))
        .unwrap_or_else(|ds| panic!("std does not pack: {ds:#?}"));
    for set in &mut b.notes {
        for n in &mut set.notes {
            n.created = CREATED.into();
        }
    }
    b
}

/// A fresh image with the embedded std installed, as `Worker::open` makes one.
fn image() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&std_bundle(), None, BUILTIN).unwrap();
    c
}

fn rel(name: &str) -> &str {
    name.strip_prefix("lib.std.").unwrap_or(name)
}

/// Whether type text `t` has effect label `label` (labels are lowercase words in rows).
fn has_label(t: &str, label: &str) -> bool {
    t.split(|c: char| !(c.is_alphanumeric() || c == '-'))
        .any(|w| w == label)
}

/// Exported terms: under `lib.std.`, with no `internal` segment.
fn exported_terms(c: &Codebase) -> Vec<Item> {
    c.ls("lib.std.")
        .unwrap()
        .into_iter()
        .filter(|i| i.kind == Kind::Term && !i.name.split('.').any(|s| s == "internal"))
        .collect()
}

/// The definitions under `lib.std.` that have a spec (spec rows are named `target/prop`, so
/// the targets come from the properties).
fn spec_targets(c: &Codebase) -> BTreeSet<String> {
    c.props()
        .unwrap()
        .into_iter()
        .filter(|p| p.kind == Kind::Spec)
        .filter_map(|p| p.target)
        .filter(|t| t.starts_with("lib.std."))
        .collect()
}

fn is_shell(c: &Codebase, name: &str) -> bool {
    c.notes(name)
        .unwrap()
        .iter()
        .any(|n| n.text.starts_with("io-shell"))
}

#[test]
fn bundle_matches_sources() {
    let built = big_stack(build_bundle);
    if std::env::var("ALANG_STD_REGEN").as_deref() == Ok("1") {
        alang_mcp::tree::write_bundle(&built, &dir("std")).unwrap();
        eprintln!("regenerated std/; rebuild and re-run without ALANG_STD_REGEN");
        return;
    }
    assert!(
        built == std_bundle(),
        "std/ is stale: run ALANG_STD_REGEN=1 cargo test -p alang-mcp --test std bundle_matches_sources"
    );
}

#[test]
fn the_version_is_the_manifests() {
    let c = image();
    let v = std_bundle().manifest.version;
    let src = c
        .stored_source(Kind::Term, "lib.std.version")
        .unwrap()
        .unwrap();
    assert!(src.contains(&format!("\"{v}\"")), "{src}");
}

#[test]
fn every_property_passes() {
    big_stack(|| {
        let mut c = image();
        let infos: Vec<_> = c
            .props()
            .unwrap()
            .into_iter()
            .filter(|p| p.name.starts_with("lib.std."))
            .collect();
        assert!(!infos.is_empty(), "std has no properties");
        let props: Vec<String> = infos.iter().map(|p| p.name.clone()).collect();
        // `Scope::All` leaves library properties out, so each owner is named: a spec by its
        // definition, a law by itself.
        let owners: BTreeSet<String> = infos
            .into_iter()
            .map(|p| p.target.unwrap_or(p.name))
            .collect();
        let mut cfg = CheckConfig {
            time: Duration::from_secs(1800),
            ..CheckConfig::default()
        };
        cfg.trial.timeout = Duration::from_secs(20);
        let mut rs = Vec::new();
        for o in owners {
            rs.extend(check(&mut c, &Scope::Named(o), &cfg).unwrap());
        }
        let bad: Vec<String> = rs
            .iter()
            .filter(|r| r.status != Status::Passed)
            .map(|r| {
                format!(
                    "{}: {:?} {:?} {:?}",
                    r.property, r.status, r.counterexample, r.fault
                )
            })
            .collect();
        assert!(bad.is_empty(), "{bad:#?}");
        let ran: BTreeSet<&str> = rs.iter().map(|r| r.property.as_str()).collect();
        for p in &props {
            assert!(ran.contains(p.as_str()), "`{p}` was not checked");
        }
    });
}

#[test]
fn exported_pure_terms_have_specs() {
    let c = image();
    let specced = spec_targets(&c);
    let mut missing = Vec::new();
    for t in exported_terms(&c) {
        if is_shell(&c, &t.name) {
            assert!(
                has_label(&t.type_text, "io"),
                "io-shell `{}` does no io",
                t.name
            );
            continue;
        }
        assert!(
            !has_label(&t.type_text, "io"),
            "`{}` does io but has no io-shell note",
            t.name
        );
        if !specced.contains(&t.name) {
            missing.push(t.name.clone());
        }
    }
    assert!(missing.is_empty(), "no spec: {missing:#?}");
}

#[test]
fn assumptions_and_div_are_inventoried() {
    let c = image();
    let got: BTreeSet<String> = c
        .assumptions()
        .unwrap()
        .into_iter()
        .filter(|a| a.name.starts_with("lib.std."))
        .map(|a| {
            assert!(!a.stale, "`{}` is stale", a.name);
            assert!(
                c.notes(&a.name)
                    .unwrap()
                    .iter()
                    .any(|n| n.text.starts_with("total:")),
                "`{}` has no `total:` note",
                a.name
            );
            rel(&a.name).to_string()
        })
        .collect();
    let want: BTreeSet<String> = ASSUMPTIONS.iter().map(|s| s.to_string()).collect();
    assert_eq!(got, want, "update ASSUMPTIONS (plan A15)");
    for t in exported_terms(&c) {
        if has_label(&t.type_text, "div") {
            assert!(
                DIVERGENT.iter().any(|(n, _)| *n == rel(&t.name)),
                "`{}` : {} may diverge; make it total, assume it, or list it in DIVERGENT",
                t.name,
                t.type_text
            );
        }
    }
}

#[test]
fn small_domains_are_exhaustive() {
    big_stack(|| {
        let mut c = image();
        let targets: BTreeSet<String> = spec_targets(&c)
            .into_iter()
            .filter(|n| n.starts_with("lib.std.char.") || n.starts_with("lib.std.int."))
            .collect();
        let cfg = CheckConfig {
            exhaustive: true,
            time: Duration::from_secs(5),
            ..CheckConfig::default()
        };
        for t in targets {
            for r in check(&mut c, &Scope::Named(t.clone()), &cfg).unwrap() {
                assert_eq!(r.status, Status::Passed, "{}", r.property);
                match r.evidence {
                    Some(Evidence::Example) => {}
                    Some(Evidence::Exhaustive { bound, complete }) => {
                        assert!(complete || bound >= 2, "{}: bound {bound}", r.property)
                    }
                    e => panic!("{}: evidence {e:?}", r.property),
                }
            }
        }
    });
}

#[test]
#[ignore = "slow: cargo test --release -p alang-mcp --test std -- --ignored"]
fn adequacy_has_no_unlisted_survivors() {
    big_stack(|| {
        let mut c = image();
        c.unmount("lib.std").unwrap(); // adequacy mutates through update (N2 D10)
        let only = std::env::var("ALANG_STD_ONLY").unwrap_or_else(|_| "lib.std.".into());
        let mut runs: Vec<(String, Option<String>)> = spec_targets(&c)
            .into_iter()
            .filter(|n| n.starts_with(&only))
            .map(|n| (n, None))
            .collect();
        assert!(!runs.is_empty(), "no spec under `{only}`");
        for (law, target) in LAW_TARGETS {
            let law = format!("lib.std.{law}");
            if law.starts_with(&only) {
                runs.push((law, Some(format!("lib.std.{target}"))));
            }
        }
        let cfg = AdequacyConfig {
            max_mutants: 100_000,
            time: Duration::from_secs(1200),
            ..AdequacyConfig::default()
        };
        let mut used = BTreeSet::new();
        let mut failures = Vec::new();
        for (name, target) in runs {
            let a = adequacy(&mut c, &name, target.as_deref(), &cfg)
                .unwrap_or_else(|d| panic!("{name}: {d:?}"));
            if a.unrun > 0 || a.capped > 0 {
                failures.push(format!("{name}: {} unrun, {} capped", a.unrun, a.capped));
            }
            if a.run == 0 {
                failures.push(format!("{name}: no mutant ran ({:?})", a.warning));
            }
            for s in &a.survived {
                match SURVIVORS.iter().position(|(subj, path, diff, _)| {
                    *subj == rel(&a.subject) && *path == s.path && *diff == s.diff
                }) {
                    Some(i) => {
                        used.insert(i);
                    }
                    None => failures.push(format!(
                        "{name}: survived {} at {}\n{}",
                        s.operator, s.path, s.diff
                    )),
                }
            }
        }
        if only == "lib.std." {
            for (i, (subj, path, _, _)) in SURVIVORS.iter().enumerate() {
                if !used.contains(&i) {
                    failures.push(format!("stale SURVIVORS entry: {subj} at {path}"));
                }
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    });
}
