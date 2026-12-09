//! `check --prove` over std (V5 spec §8): records how many properties are proved, with no
//! mismatch between the solver and evaluation and no refutation (std passes).
//!   cargo test --release -p alang-mcp --test std_prove -- --ignored --nocapture

use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

use alang_check::{CheckConfig, ProofStatus, ProveConfig, Scope, Status, check};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::{Codebase, Kind};

/// Runs `f` on a thread with the worker's stack: checking needs deep recursion.
fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(alang_mcp::worker::STACK)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap_or_else(|p| std::panic::resume_unwind(p))
}

/// A fresh image with the embedded std installed, as `Worker::open` makes one.
fn image() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&std_bundle(), None, BUILTIN).unwrap();
    c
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

/// The laws under `lib.std.` (properties with no target).
fn laws(c: &Codebase) -> BTreeSet<String> {
    c.props()
        .unwrap()
        .into_iter()
        .filter(|p| p.target.is_none() && p.name.starts_with("lib.std."))
        .map(|p| p.name)
        .collect()
}

/// A not-attempted reason split for grouping: the cause ("uses String", "uses a function value",
/// "possible division by zero at …") and where it was met (the definition after ` in `, if any).
fn reason_parts(reason: &str) -> (String, String) {
    match reason.split_once(" in ") {
        Some((cause, at)) => (cause.trim().to_string(), at.trim().to_string()),
        None => (reason.trim().to_string(), "-".to_string()),
    }
}

fn rel(name: &str) -> &str {
    name.strip_prefix("lib.std.").unwrap_or(name)
}

#[test]
#[ignore = "slow: cargo test --release -p alang-mcp --test std_prove -- --ignored"]
fn std_proves_with_no_mismatches() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    big_stack(|| {
        let started = Instant::now();
        let mut c = image();
        let mut known = spec_targets(&c);
        known.extend(laws(&c));
        assert!(!known.is_empty(), "std has no properties");
        // Callee first, as one `check --prove` over them would go (V6): a caller checked
        // before its callee's props are proved gets a modular key that is stale at the end.
        let props: Vec<_> = c
            .props()
            .unwrap()
            .into_iter()
            .filter(|p| known.contains(p.target.as_deref().unwrap_or(&p.name)))
            .collect();
        let mut owners: Vec<String> = Vec::new();
        for i in alang_check::callee_first(&c, &props).unwrap() {
            let o = props[i]
                .target
                .clone()
                .unwrap_or_else(|| props[i].name.clone());
            if !owners.contains(&o) {
                owners.push(o);
            }
        }
        let cfg = CheckConfig {
            time: Duration::from_secs(600),
            prove: Some(ProveConfig::default()),
            ..CheckConfig::default()
        };
        let mut rs = Vec::new();
        for o in &owners {
            rs.extend(check(&mut c, &Scope::Named(o.clone()), &cfg).unwrap());
        }

        let mut proved: Vec<String> = Vec::new();
        let mut not_attempted: BTreeMap<String, BTreeMap<String, Vec<String>>> = BTreeMap::new();
        let mut unknown: Vec<String> = Vec::new();
        let mut timeout: Vec<String> = Vec::new();
        let mut other: Vec<String> = Vec::new();
        let mut mismatches: Vec<String> = Vec::new();
        let mut preconditions: Vec<String> = Vec::new();
        let mut refuted: Vec<String> = Vec::new();
        let mut failed: Vec<String> = Vec::new();
        for r in &rs {
            for w in &r.warnings {
                if w.code == "check.smt_mismatch" {
                    mismatches.push(format!("{}: {}", r.property, w.message));
                }
                if w.code == "spec.precondition" {
                    preconditions.push(format!("{}: {}", r.property, w.message));
                }
            }
            if r.status != Status::Passed {
                failed.push(format!(
                    "{}: {:?} {:?} {:?}",
                    r.property, r.status, r.counterexample, r.fault
                ));
            }
            let reason = || {
                r.proof
                    .as_ref()
                    .and_then(|p| p.reason.clone())
                    .unwrap_or_default()
            };
            match r.proof.as_ref().map(|p| p.status) {
                Some(ProofStatus::Proved) => {
                    let p = r.proof.as_ref().unwrap();
                    let mut line =
                        format!("{} [{}]", r.property, p.method.as_deref().unwrap_or("?"));
                    if !p.callees.is_empty() {
                        line.push_str(&format!(" modular via {}", p.callees.join(", ")));
                    }
                    if !p.assumptions.is_empty() {
                        line.push_str(&format!(" assuming {}", p.assumptions.join(", ")));
                    }
                    proved.push(line);
                }
                Some(ProofStatus::NotAttempted) => {
                    let (cause, mut at) = reason_parts(&reason());
                    if at == r.property {
                        at = "(the property itself)".into();
                    }
                    not_attempted
                        .entry(cause)
                        .or_default()
                        .entry(at)
                        .or_default()
                        .push(rel(&r.property).to_string())
                }
                Some(ProofStatus::Unknown) => unknown.push(format!("{}: {}", r.property, reason())),
                Some(ProofStatus::Timeout) => timeout.push(format!("{}: {}", r.property, reason())),
                Some(ProofStatus::Refuted) => refuted.push(format!(
                    "{}: {} {:?}",
                    r.property,
                    reason(),
                    r.counterexample
                )),
                Some(s) => other.push(format!("{}: {} {}", r.property, s.as_str(), reason())),
                None => other.push(format!("{}: no proof record", r.property)),
            }
        }

        let count = |m: &BTreeMap<String, Vec<String>>| m.values().map(Vec::len).sum::<usize>();
        let na: usize = not_attempted.values().map(count).sum();
        println!(
            "\n=== check --prove over std ({} properties, {} owners, {:.1?}) ===",
            rs.len(),
            owners.len(),
            started.elapsed()
        );
        // What stays proved once the run is over: a modular proof whose key went stale later in
        // the run is proved in-run but not persisted.
        let persisted: BTreeSet<String> = alang_check::cached_all(&c)
            .unwrap()
            .into_iter()
            .filter(|r| r.evidence == Some(alang_check::Evidence::Proved))
            .map(|r| r.property)
            .filter(|n| rs.iter().any(|r| r.property == *n))
            .collect();
        let modular = rs
            .iter()
            .filter(|r| r.proof.as_ref().is_some_and(|p| !p.callees.is_empty()))
            .count();
        println!(
            "proved: {} in-run ({modular} modular), {} persisted",
            proved.len(),
            persisted.len()
        );
        for p in &proved {
            println!("  {p}");
        }
        for r in &rs {
            let in_run = r
                .proof
                .as_ref()
                .is_some_and(|p| p.status == ProofStatus::Proved);
            if in_run && !persisted.contains(&r.property) {
                println!("  not persisted: {}", r.property);
            }
        }
        println!("not_attempted: {na}");
        let mut groups: Vec<_> = not_attempted.iter().collect();
        groups.sort_by_key(|(k, m)| (std::cmp::Reverse(count(m)), (*k).clone()));
        for (cause, at) in groups {
            println!("  [{}] {cause}", count(at));
            let mut places: Vec<_> = at.iter().collect();
            places.sort_by_key(|(k, v)| (std::cmp::Reverse(v.len()), (*k).clone()));
            for (place, ps) in places {
                println!("      [{}] in {}: {}", ps.len(), rel(place), ps.join(", "));
            }
        }
        println!("unknown: {}", unknown.len());
        for p in &unknown {
            println!("  {p}");
        }
        println!("timeout: {}", timeout.len());
        for p in &timeout {
            println!("  {p}");
        }
        println!("other: {}", other.len());
        for p in &other {
            println!("  {p}");
        }
        println!(
            "refuted: {}  mismatches: {}  failed: {}  preconditions: {}",
            refuted.len(),
            mismatches.len(),
            failed.len(),
            preconditions.len()
        );

        assert!(mismatches.is_empty(), "smt mismatches: {mismatches:#?}");
        // N5b B22: std's own calls satisfy every requires row.
        assert!(
            preconditions.is_empty(),
            "std violates its own requires rows: {preconditions:#?}"
        );
        assert!(refuted.is_empty(), "std properties refuted: {refuted:#?}");
        assert!(failed.is_empty(), "std properties failed: {failed:#?}");
        // S1 (spec §8): reordering arguments must not lose proofs.
        // V5.1 (Task 12): 181 proved in-run on std 0.9.0 (was 92 at Task 0); floor 5% below.
        const PROVED_FLOOR: usize = 171;
        assert!(
            proved.len() >= PROVED_FLOOR,
            "{} proved, below the floor {PROVED_FLOOR}",
            proved.len()
        );
    });
}
