//! The text the CLI prints for the reports it shares with the MCP tools.

use alang_check::CheckResult;
use alang_mcp::tools::{
    DefineReport, FindReport, LsReport, MutationChecks, UpdateReport, ViewReport,
};
use alang_store::{Kind, MemberRef};

/// The line `define`, `find` and `import` print for an item.
pub fn item_line(i: &alang_store::Item) -> String {
    match i.kind {
        Kind::Data | Kind::Effect => i.type_text.clone(),
        Kind::Term | Kind::Spec | Kind::Law => format!("{} : {}", i.name, i.type_text),
        Kind::Assumption => format!("(assume-total {})", i.name),
    }
}

/// One line per check result: `name: status` with a pass's evidence (and, for random trials,
/// the seed), then the counterexample (with what found it: the seed, the size at which
/// enumeration found it, or the solver) or fault, a drift mark, and, under `--prove`, why a
/// property was not proved; then any warnings.
pub fn check_line(r: &CheckResult) -> String {
    use alang_check::{Evidence, ProofStatus, Status};
    let mut s = format!("{}: {}", r.property, r.status_text());
    if r.status == Status::Passed && r.evidence == Some(Evidence::Sampled) {
        s.pop();
        s.push_str(&format!(", seed {})", r.seed));
    }
    if let Some(ce) = &r.counterexample {
        // A refutation keeps sampling's seed and evidence (A16), but the solver found it.
        let refuted = r.proof.as_ref().map(|p| p.status) == Some(ProofStatus::Refuted);
        let found = match r.evidence {
            _ if refuted => "found by the solver".to_string(),
            Some(Evidence::Exhaustive { bound, .. }) => format!("exhaustive, size {bound}"),
            _ => format!("seed {}", r.seed),
        };
        s.push_str(&format!(" with {} ({found})", ce.join(" ")));
    }
    if let Some(f) = &r.fault {
        s.push_str(&format!(" ({f})"));
    }
    if r.drifted {
        s.push_str(" [drifted: re-approve with `alang lock`]");
    }
    // `--prove` on a property it didn't prove: say why, after the evidence it kept.
    if let Some(p) = r.proof.as_ref().filter(|p| p.status != ProofStatus::Proved) {
        s.push_str(&format!("; proof: {}", p.status.as_str()));
        if let Some(why) = &p.reason {
            s.push_str(&format!(" ({why})"));
        }
    }
    for w in &r.warnings {
        s.push_str(&format!("; warning {}: {}", w.code, w.message));
    }
    s
}

/// The check lines after a mutation. A check that errors or panics must not fail the mutation
/// that already committed, so it becomes one `checks: unchecked (...)` line saying why.
pub fn mutation_check_lines(checks: &MutationChecks) -> Vec<String> {
    match checks {
        Ok(rs) => rs.iter().map(check_line).collect(),
        Err(why) => vec![format!("checks: unchecked ({why})")],
    }
}

/// `define`'s lines: each item (a Term whose effect row was inferred marked, Q1), then the
/// warnings, then the checks.
pub fn define_lines(r: &DefineReport) -> Vec<String> {
    let d = &r.defined;
    let mut out: Vec<String> = d
        .items
        .iter()
        .map(|i| {
            let line = item_line(i);
            if i.kind == Kind::Term && d.effects_inferred.contains(&i.name) {
                format!("{line}  ; effects inferred: an arrow written without ! constrains nothing")
            } else {
                line
            }
        })
        .collect();
    out.extend(
        d.warnings
            .iter()
            .map(|w| format!("warning {}: {}", w.code, w.message)),
    );
    out.extend(mutation_check_lines(&r.checks));
    out
}

/// `update`'s lines (C6 spec §5.1): `moved KIND NAME OLD -> NEW` (`(new)` when there is no
/// old hash), `todo KIND NAME: REASON`, the check lines, and `refines LAW: mapped M1, M2`.
pub fn update_lines(r: &UpdateReport) -> Vec<String> {
    let short = |m: &MemberRef| m.hash.short();
    let u = &r.updated;
    let mut out = Vec::new();
    for m in &u.moved {
        let old = m.old.as_ref().map_or_else(|| "(new)".to_string(), short);
        out.push(format!(
            "moved {} {} {old} -> {}",
            m.kind.as_str(),
            m.name,
            short(&m.new)
        ));
    }
    for t in &u.todo {
        out.push(format!("todo {} {}: {}", t.kind.as_str(), t.name, t.reason));
    }
    out.extend(mutation_check_lines(&r.checks));
    for f in &u.refines {
        out.push(format!("refines {}: mapped {}", f.law, f.mapped.join(", ")));
    }
    out
}

/// `view`'s lines (C6 spec §5.2): a `; KIND NAME : TYPE  #HASH8` header (a data type or effect
/// shows its head instead), the source, then the spec with its checks and locks, a law's checks,
/// the item's lock, a splice's expansion and the notes marker. Every line that isn't source
/// begins with `;`.
pub fn view_lines(r: &ViewReport) -> Vec<String> {
    let i = &r.view.item;
    let mut out = vec![match i.kind {
        Kind::Data => format!("; data {}  #{}", i.type_text, i.hash.short()),
        // An effect's head already reads `effect NAME`.
        Kind::Effect => format!("; {}  #{}", i.type_text, i.hash.short()),
        _ => format!(
            "; {} {} : {}  #{}",
            i.kind.as_str(),
            i.name,
            i.type_text,
            i.hash.short()
        ),
    }];
    out.extend(r.view.source.lines().map(str::to_string));
    if let Some(s) = &r.spec {
        out.push("; spec".into());
        out.extend(s.source.lines().map(str::to_string));
        out.extend(s.checks.iter().map(|c| format!("; {}", check_line(c))));
        out.extend(
            s.locks
                .iter()
                .map(|(p, l)| format!("; lock {p}: {}", l.state.as_str())),
        );
    }
    if let Some(cs) = &r.law_checks {
        out.extend(cs.iter().map(|c| format!("; {}", check_line(c))));
    }
    if let Some(l) = &r.lock {
        out.push(format!("; lock {}: {}", i.name, l.state.as_str()));
    }
    match &r.expanded {
        Some(Ok(src)) => {
            out.push("; expanded".into());
            out.extend(src.lines().map(str::to_string));
        }
        Some(Err(d)) => out.push(format!("; expanded_error {}: {}", d.code, d.message)),
        None => {}
    }
    if let Some(n) = &r.view.notes {
        out.push(format!("{} (read them with `alang notes`)", n.marker()));
    }
    out
}

/// `ls`'s lines (C6 spec §5.3): each item's line, then `  [CHECK]` for a spec property or law
/// with a cached status, then `  (notes: N)` when the name has notes.
pub fn ls_lines(r: &LsReport) -> Vec<String> {
    r.items
        .iter()
        .map(|i| {
            let mut s = item_line(i);
            if let Some(c) = r.check.get(&(i.kind, i.name.clone())) {
                s.push_str(&format!("  [{c}]"));
            }
            if i.notes > 0 {
                s.push_str(&format!("  (notes: {})", i.notes));
            }
            s
        })
        .collect()
}

/// `find`'s lines: each item's line; a docs match adds `  notes: #1 #2`, its matching notes.
pub fn find_lines(r: &FindReport) -> Vec<String> {
    r.items
        .iter()
        .map(|i| {
            if i.matched_notes.is_empty() {
                item_line(i)
            } else {
                let ids: Vec<String> = i.matched_notes.iter().map(|n| format!("#{n}")).collect();
                format!("{}  notes: {}", item_line(i), ids.join(" "))
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_failed_check_becomes_one_unchecked_line() {
        assert_eq!(
            mutation_check_lines(&Err("internal: the checker panicked".to_string())),
            vec!["checks: unchecked (internal: the checker panicked)".to_string()]
        );
        assert_eq!(
            mutation_check_lines(&Err("store.broken: boom".to_string())),
            vec!["checks: unchecked (store.broken: boom)".to_string()]
        );
        assert!(mutation_check_lines(&Ok(vec![])).is_empty());
    }

    #[test]
    fn update_lines_cover_each_kind_of_line() {
        use alang_store::{Hash, Moved, Refinement, TodoItem, Updated};
        let at = |b: u8| MemberRef {
            hash: Hash([b; 32]),
            idx: 0,
        };
        let r = UpdateReport {
            updated: Updated {
                moved: vec![
                    Moved {
                        kind: Kind::Term,
                        name: "k".into(),
                        old: Some(at(0xab)),
                        new: at(0xcd),
                    },
                    Moved {
                        kind: Kind::Law,
                        name: "l".into(),
                        old: None,
                        new: at(0x01),
                    },
                ],
                todo: vec![TodoItem {
                    kind: Kind::Term,
                    name: "use-k".into(),
                    reason: "type changed".into(),
                }],
                refines: vec![Refinement {
                    law: "geo.l".into(),
                    mapped: vec!["a".into(), "b".into()],
                }],
            },
            checks: Err("store.broken: boom".into()),
        };
        assert_eq!(
            update_lines(&r),
            [
                "moved term k abababab -> cdcdcdcd",
                "moved law l (new) -> 01010101",
                "todo term use-k: type changed",
                "checks: unchecked (store.broken: boom)",
                "refines geo.l: mapped a, b",
            ]
        );
    }

    fn item(kind: Kind, name: &str, type_text: &str, notes: u32) -> alang_store::Item {
        alang_store::Item {
            kind,
            name: name.into(),
            hash: alang_store::Hash([0x1a; 32]),
            idx: 0,
            type_text: type_text.into(),
            notes,
            matched_notes: vec![],
        }
    }

    #[test]
    fn ls_lines_add_the_check_and_notes() {
        let r = LsReport {
            items: vec![
                item(Kind::Term, "f", "(-> Int Int)", 2),
                item(Kind::Spec, "f/p", "(-> Int Bool)", 0),
                item(Kind::Data, "List", "(List a)", 0),
            ],
            check: [(
                (Kind::Spec, "f/p".to_string()),
                "passed (exhaustive ≤4)".to_string(),
            )]
            .into_iter()
            .collect(),
        };
        assert_eq!(
            ls_lines(&r),
            [
                "f : (-> Int Int)  (notes: 2)",
                "f/p : (-> Int Bool)  [passed (exhaustive ≤4)]",
                "(List a)",
            ]
        );
    }

    #[test]
    fn view_lines_show_the_header_source_and_expansion() {
        let view = |i| alang_store::Viewed {
            item: i,
            source: "(def two (splice 2))".into(),
            notes: None,
            spec: None,
        };
        let r = ViewReport {
            view: view(item(Kind::Term, "two", "Int", 0)),
            spec: None,
            law_checks: None,
            lock: None,
            expanded: Some(Ok("2".into())),
        };
        assert_eq!(
            view_lines(&r),
            [
                "; term two : Int  #1a1a1a1a",
                "(def two (splice 2))",
                "; expanded",
                "2",
            ]
        );
        let r = ViewReport {
            view: view(item(Kind::Effect, "Walk", "effect Walk", 0)),
            spec: None,
            law_checks: None,
            lock: None,
            expanded: None,
        };
        assert_eq!(view_lines(&r)[0], "; effect Walk  #1a1a1a1a");
    }
}
