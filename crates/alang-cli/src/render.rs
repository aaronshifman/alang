//! The text the CLI prints for the reports it shares with the MCP tools.

use alang_check::CheckResult;
use alang_mcp::tools::{
    DefineReport, FindReport, LsReport, MutationChecks, UpdateReport, ViewReport,
};
use alang_store::{HoleInfo, Kind, MemberRef, TodoItem};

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
    match r.proof.as_ref() {
        // V5.1 R8 (D4): a proof whose requires guard went undecided says so.
        Some(p) if p.status == ProofStatus::Proved => {
            if let Some(note) = &p.reason {
                s.push_str(&format!("; proof note: {note}"));
            }
        }
        Some(p) => {
            s.push_str(&format!("; proof: {}", p.status.as_str()));
            if let Some(why) = &p.reason {
                s.push_str(&format!(" ({why})"));
            }
        }
        None => {}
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

/// `line`, marked when it is for a Term whose effect row was inferred (Q1).
fn inferred_mark(line: String, kind: Kind, name: &str, inferred: &[String]) -> String {
    if kind == Kind::Term && inferred.iter().any(|n| n == name) {
        format!("{line}  ; effects inferred: an arrow written without ! constrains nothing")
    } else {
        line
    }
}

/// A mutation's warning lines.
fn warning_lines(warnings: &[alang_syntax::Diagnostic]) -> impl Iterator<Item = String> + '_ {
    warnings
        .iter()
        .map(|w| format!("warning {}: {}", w.code, w.message))
}

/// A hole's report on one line (TH1): `?1 : Int  effects: [io]  locals: x : Int  try: x,
/// (inc x)`, the effects left out when the row is empty, and the locals and candidate fills
/// when there are none.
fn hole_text(h: &HoleInfo) -> String {
    let mut s = format!("{} : {}", h.label, h.expected);
    if h.effects != "[]" {
        s.push_str(&format!("  effects: {}", h.effects));
    }
    if !h.locals.is_empty() {
        let locals: Vec<String> = h.locals.iter().map(|(n, t)| format!("{n} : {t}")).collect();
        s.push_str(&format!("  locals: {}", locals.join(", ")));
    }
    if !h.candidates.is_empty() {
        s.push_str(&format!("  try: {}", h.candidates.join(", ")));
    }
    s
}

/// A todo entry's lines: `todo KIND NAME: REASON`, then one indented line per hole (TH1).
pub fn todo_lines(t: &TodoItem) -> Vec<String> {
    let mut out = vec![format!("todo {} {}: {}", t.kind.as_str(), t.name, t.reason)];
    out.extend(t.holes.iter().map(|h| format!("  {}", hole_text(h))));
    out
}

/// `define`'s lines: each item (a Term whose effect row was inferred marked, Q1), then the
/// todo entries of names stored with holes or reaching one (TH1), the warnings and the checks.
pub fn define_lines(r: &DefineReport) -> Vec<String> {
    let d = &r.defined;
    let mut out: Vec<String> = d
        .items
        .iter()
        .map(|i| inferred_mark(item_line(i), i.kind, &i.name, &d.effects_inferred))
        .collect();
    out.extend(d.todo.iter().flat_map(todo_lines));
    out.extend(warning_lines(&d.warnings));
    out.extend(mutation_check_lines(&r.checks));
    out
}

/// `update`'s lines (C6 spec §5.1): `moved KIND NAME OLD -> NEW` (`(new)` when there is no
/// old hash; marked as `define` marks an item whose effect row was inferred), `todo KIND NAME:
/// REASON` (with its holes, as `todo_lines`), the warnings, the check lines, and
/// `refines LAW: mapped M1, M2`. `fill` prints these too.
pub fn update_lines(r: &UpdateReport) -> Vec<String> {
    let short = |m: &MemberRef| m.hash.short();
    let u = &r.updated;
    let mut out = Vec::new();
    for m in &u.moved {
        let old = m.old.as_ref().map_or_else(|| "(new)".to_string(), short);
        let line = format!(
            "moved {} {} {old} -> {}",
            m.kind.as_str(),
            m.name,
            short(&m.new)
        );
        out.push(inferred_mark(line, m.kind, &m.name, &u.effects_inferred));
    }
    out.extend(u.todo.iter().flat_map(todo_lines));
    out.extend(warning_lines(&u.warnings));
    out.extend(mutation_check_lines(&r.checks));
    for f in &u.refines {
        out.push(format!("refines {}: mapped {}", f.law, f.mapped.join(", ")));
    }
    out
}

/// `view`'s lines (C6 spec §5.2): a `; KIND NAME : TYPE  #HASH8` header (a data type or effect
/// shows its head instead; without a type, ` : TYPE` is left out), the source, then the spec
/// with its checks and locks, a law's checks, an effect's or a handler's conformance rows
/// (`; conformances:` or `; conforms:`), the item's lock, a splice's expansion, the holes
/// (`; holes:`, each with its places in the source) and the notes marker. Every line that isn't
/// source begins with `;`.
pub fn view_lines(r: &ViewReport) -> Vec<String> {
    let i = &r.view.item;
    let mut out = vec![match i.kind {
        Kind::Data => format!("; data {}  #{}", i.type_text, i.hash.short()),
        // An effect's head already reads `effect NAME`.
        Kind::Effect => format!("; {}  #{}", i.type_text, i.hash.short()),
        // An assumption, or a term with no current name, has no type to show.
        _ if i.type_text.is_empty() => {
            format!("; {} {}  #{}", i.kind.as_str(), i.name, i.hash.short())
        }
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
    // An effect's laws are in its source; its conformance rows, or a handler's, follow (V8).
    if !r.conformances.is_empty() {
        let effect = i.kind == Kind::Effect;
        out.push(
            if effect {
                "; conformances:"
            } else {
                "; conforms:"
            }
            .into(),
        );
        out.extend(r.conformances.iter().map(|c| {
            let owner = if effect { &c.handler } else { &c.effect };
            format!("; {owner}/{}: {}", c.law, c.status)
        }));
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
    if !r.view.holes.is_empty() {
        out.push("; holes:".into());
        out.extend(r.view.holes.iter().map(|h| {
            let at: Vec<String> = h
                .spans
                .iter()
                .map(|s| format!("line {}, column {}", s.line, s.column))
                .collect();
            if at.is_empty() {
                format!("; {}", hole_text(h))
            } else {
                format!("; {}  at {}", hole_text(h), at.join("; "))
            }
        }));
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

    /// V5.1 R8: a vacuous proof says why after the sampled evidence; a proved proof's reason
    /// is a note.
    #[test]
    fn check_lines_show_a_vacuous_proof_and_a_proof_note() {
        use alang_check::{Evidence, Proof, ProofStatus, Status};
        let result = |evidence, status, reason: &str| CheckResult {
            property: "f/up".into(),
            status: Status::Passed,
            counterexample: None,
            fault: None,
            seed: 7,
            trials: 100,
            discarded: Some(100),
            warnings: vec![],
            drifted: false,
            evidence: Some(evidence),
            proof: Some(Proof {
                status,
                method: (status == ProofStatus::Proved).then(|| "smt".into()),
                solver: Some("z3 5.4.1".into()),
                assumptions: vec![],
                reason: Some(reason.into()),
                callees: vec![],
            }),
        };
        let vacuous = result(
            Evidence::Sampled,
            ProofStatus::Vacuous,
            "requires never holds",
        );
        assert!(
            check_line(&vacuous).ends_with("; proof: vacuous (requires never holds)"),
            "{}",
            check_line(&vacuous)
        );
        let noted = result(
            Evidence::Proved,
            ProofStatus::Proved,
            "could not check that the requires can hold (the solver ran out of time (200 ms))",
        );
        assert_eq!(
            check_line(&noted),
            "f/up: passed (proved); proof note: could not check that the requires can hold (the solver ran out of time (200 ms))"
        );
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
                    holes: Vec::new(),
                }],
                refines: vec![Refinement {
                    law: "geo.l".into(),
                    mapped: vec!["a".into(), "b".into()],
                }],
                effects_inferred: vec!["k".into()],
                warnings: vec![alang_syntax::Diagnostic::new(
                    "effect.main_unhandled",
                    "`main` performs Walk",
                )],
            },
            checks: Err("store.broken: boom".into()),
        };
        assert_eq!(
            update_lines(&r),
            [
                "moved term k abababab -> cdcdcdcd  ; effects inferred: an arrow written without ! constrains nothing",
                "moved law l (new) -> 01010101",
                "todo term use-k: type changed",
                "warning effect.main_unhandled: `main` performs Walk",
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
                item(Kind::Spec, "f/pre", "(-> Int Bool)", 0),
                item(Kind::Data, "List", "(List a)", 0),
                item(Kind::Data, "T", "T (opaque) (canonical-via t-id)", 0),
            ],
            check: [
                (
                    (Kind::Spec, "f/p".to_string()),
                    "passed (exhaustive ≤4)".to_string(),
                ),
                (
                    (Kind::Spec, "f/pre".to_string()),
                    "precondition".to_string(),
                ),
            ]
            .into_iter()
            .collect(),
        };
        assert_eq!(
            ls_lines(&r),
            [
                "f : (-> Int Int)  (notes: 2)",
                "f/p : (-> Int Bool)  [passed (exhaustive ≤4)]",
                "f/pre : (-> Int Bool)  [precondition]",
                "(List a)",
                "T (opaque) (canonical-via t-id)",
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
            holes: Vec::new(),
        };
        let r = ViewReport {
            view: view(item(Kind::Term, "two", "Int", 0)),
            spec: None,
            law_checks: None,
            lock: None,
            expanded: Some(Ok("2".into())),
            laws: vec![],
            conformances: vec![],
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
            laws: vec![],
            conformances: vec![],
        };
        assert_eq!(view_lines(&r)[0], "; effect Walk  #1a1a1a1a");
        let r = report(
            item(Kind::Data, "T", "T (opaque) (canonical-via t-id)", 0),
            "",
        );
        assert_eq!(
            view_lines(&r)[0],
            "; data T (opaque) (canonical-via t-id)  #1a1a1a1a"
        );
    }

    fn report(i: alang_store::Item, source: &str) -> ViewReport {
        ViewReport {
            view: alang_store::Viewed {
                item: i,
                source: source.into(),
                notes: None,
                spec: None,
                holes: Vec::new(),
            },
            spec: None,
            law_checks: None,
            lock: None,
            expanded: None,
            laws: vec![],
            conformances: vec![],
        }
    }

    fn lock(state: alang_store::LockState) -> alang_store::LockView {
        alang_store::LockView {
            state,
            approved_source: None,
            moved_helpers: vec![],
            helpers_unknown: false,
        }
    }

    fn failed(property: &str) -> CheckResult {
        CheckResult {
            property: property.into(),
            status: alang_check::Status::Failed,
            counterexample: Some(vec!["0".into()]),
            fault: None,
            seed: 7,
            trials: 1,
            discarded: None,
            warnings: vec![],
            drifted: false,
            evidence: None,
            proof: None,
        }
    }

    #[test]
    fn view_headers_leave_out_a_missing_type() {
        let header = |i| view_lines(&report(i, ""))[0].clone();
        assert_eq!(
            header(item(Kind::Assumption, "f", "", 0)),
            "; assumption f  #1a1a1a1a"
        );
        assert_eq!(
            header(item(Kind::Term, "f#1a1a1a1a", "", 0)),
            "; term f#1a1a1a1a  #1a1a1a1a"
        );
        assert_eq!(
            header(item(Kind::Spec, "f/p", "(-> Int Bool)", 0)),
            "; spec f/p : (-> Int Bool)  #1a1a1a1a"
        );
        assert_eq!(
            header(item(Kind::Law, "l", "(-> Int Bool)", 0)),
            "; law l : (-> Int Bool)  #1a1a1a1a"
        );
    }

    #[test]
    fn view_lines_show_checks_locks_errors_and_notes() {
        use alang_store::LockState::{Drifted, Locked};
        let mut r = report(
            item(Kind::Law, "l", "(-> Int Bool)", 0),
            "(law l (fn (x) false))",
        );
        r.law_checks = Some(vec![failed("l")]);
        r.lock = Some(lock(Drifted));
        r.view.notes = Some(alang_store::NoteSummary {
            count: 2,
            stale: 1,
            chars: 412,
        });
        assert_eq!(
            view_lines(&r),
            [
                "; law l : (-> Int Bool)  #1a1a1a1a",
                "(law l (fn (x) false))",
                "; l: failed with 0 (seed 7)",
                "; lock l: drifted",
                "; notes: 2 (1 stale), 412 chars (read them with `alang notes`)",
            ]
        );
        let mut r = report(
            item(Kind::Term, "f", "(-> Int Int)", 0),
            "(def f (splice (g)))",
        );
        r.spec = Some(alang_mcp::tools::SpecPart {
            source: "(spec f : (-> Int Int) (prop p (fn (x) false)))".into(),
            checks: vec![failed("f/p")],
            locks: vec![("f/p".into(), lock(Locked))],
        });
        r.lock = Some(lock(Locked));
        r.expanded = Some(Err(alang_syntax::Diagnostic::new(
            "splice.io",
            "it printed",
        )));
        assert_eq!(
            view_lines(&r),
            [
                "; term f : (-> Int Int)  #1a1a1a1a",
                "(def f (splice (g)))",
                "; spec",
                "(spec f : (-> Int Int) (prop p (fn (x) false)))",
                "; f/p: failed with 0 (seed 7)",
                "; lock f/p: locked",
                "; lock f: locked",
                "; expanded_error splice.io: it printed",
            ]
        );
    }
}
