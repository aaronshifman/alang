//! The text the CLI prints for the reports it shares with the MCP tools.

use alang_check::CheckResult;
use alang_mcp::tools::{
    CONTEXT_CAP, ContextReport, DefineReport, FindReport, LsReport, MutationChecks, UpdateReport,
    ViewReport,
};
use alang_store::{HoleInfo, Kind, MemberRef, TodoItem};
use serde_json::Value;

/// The last line `define`, `update` and `fill` print for a dry run (W1a).
pub const DRY_RUN_LINE: &str = "dry run: nothing changed";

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
    if let Some(f) = &t.fix {
        // The hash shortened as replies print it; a member after the first keeps its `:N`.
        let (hex, member) = f.at.split_at(f.at.find(':').unwrap_or(f.at.len()));
        out.push(format!(
            "  fix: patch {} with {} (at {}{member})",
            f.path,
            f.source,
            &hex[..8.min(hex.len())]
        ));
    }
    out
}

/// `define`'s lines: each item (a Term whose effect row was inferred marked, Q1), then the
/// todo entries of names stored with holes or reaching one (TH1), the warnings and the checks;
/// a dry run ends with `dry run: nothing changed`.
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
    if r.dry_run {
        out.push(DRY_RUN_LINE.to_string());
    }
    out
}

/// `update`'s lines (C6 spec §5.1): `moved KIND NAME OLD -> NEW` (`(new)` when there is no
/// old hash; marked as `define` marks an item whose effect row was inferred), `todo KIND NAME:
/// REASON` (with its holes, as `todo_lines`), the warnings, the check lines, and
/// `refines LAW: mapped M1, M2`. `fill` prints these too; a dry run ends with
/// `dry run: nothing changed`.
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
    if r.dry_run {
        out.push(DRY_RUN_LINE.to_string());
    }
    out
}

/// The report behind an `update` reply (`tools::update_json`), as far as `update_lines` prints
/// it: `debug_redefine`'s `commit` is that reply, and `redefine --commit` prints it as
/// `alang update` does (D2c B14). What the lines leave out (hole spans) is left empty; an
/// unknown kind reads as a term, and an unknown status as unchecked.
pub fn update_report_of(v: &Value) -> UpdateReport {
    let text = |v: &Value| v.as_str().unwrap_or_default().to_string();
    let texts =
        |v: &Value| -> Vec<String> { v.as_array().into_iter().flatten().map(text).collect() };
    let kind = |v: &Value| {
        Kind::ALL
            .into_iter()
            .find(|k| v.as_str() == Some(k.as_str()))
            .unwrap_or(Kind::Term)
    };
    // `HASH` or `HASH:N`, as `update_json` writes a member.
    let member = |v: &Value| {
        let s = v.as_str()?;
        let (h, idx) = s.split_once(':').unwrap_or((s, "0"));
        Some(MemberRef {
            hash: alang_store::Hash::from_hex(h)?,
            idx: idx.parse().ok()?,
        })
    };
    let entries = |v: &Value| v.as_array().cloned().unwrap_or_default();
    let mut effects_inferred = Vec::new();
    let mut moved = Vec::new();
    for m in entries(&v["moved"]) {
        if m["effects_inferred"] == true {
            effects_inferred.push(text(&m["name"]));
        }
        // `update_json` writes every member it moved: an unparsable one is a format drift.
        debug_assert!(
            member(&m["new"]).is_some() && (m["old"].is_null() || member(&m["old"]).is_some()),
            "an unparsable `moved` entry: {m}"
        );
        moved.extend(member(&m["new"]).map(|new| alang_store::Moved {
            kind: kind(&m["kind"]),
            name: text(&m["name"]),
            old: member(&m["old"]),
            new,
            old_type: m["old_type"].as_str().map(str::to_string),
            new_type: m["new_type"].as_str().map(str::to_string),
        }));
    }
    let hole = |h: &Value| HoleInfo {
        label: text(&h["label"]),
        number: h["number"].as_u64().unwrap_or_default() as u32,
        name: h["name"].as_str().map(str::to_string),
        paths: texts(&h["paths"]),
        spans: Vec::new(),
        expected: text(&h["expected"]),
        effects: text(&h["effects"]),
        locals: entries(&h["locals"])
            .iter()
            .map(|l| (text(&l["name"]), text(&l["type"])))
            .collect(),
        candidates: texts(&h["candidates"]),
    };
    let todo = entries(&v["todo"])
        .iter()
        .map(|t| TodoItem {
            kind: kind(&t["kind"]),
            name: text(&t["name"]),
            reason: text(&t["reason"]),
            holes: entries(&t["holes"]).iter().map(hole).collect(),
            fix: serde_json::from_value(t["fix"]["patch"].clone()).ok(),
        })
        .collect();
    let warnings = entries(&v["warnings"])
        .iter()
        .map(|w| alang_syntax::Diagnostic::new(text(&w["code"]), text(&w["message"])))
        .collect();
    let refines = entries(&v["refines"])
        .iter()
        .map(|r| alang_store::Refinement {
            law: text(&r["law"]),
            mapped: texts(&r["mapped"]),
        })
        .collect();
    let checks = entries(&v["checks"]);
    // A check that could not run is one entry without a property (`checks_value`).
    let checks = match checks.as_slice() {
        [c] if c["property"].is_null() => Err(text(&c["fault"])),
        cs => Ok(cs.iter().map(check_result_of).collect()),
    };
    UpdateReport {
        updated: alang_store::Updated {
            moved,
            todo,
            refines,
            effects_inferred,
            warnings,
        },
        checks,
        dry_run: v["dry_run"].as_bool().unwrap_or(false),
    }
}

/// A check result as the tools' replies give it, as far as `check_line` prints it.
fn check_result_of(c: &Value) -> CheckResult {
    use alang_check::{Evidence, Proof, ProofStatus, Status, Warning};
    let text = |v: &Value| v.as_str().map(str::to_string);
    let texts = |v: &Value| -> Vec<String> {
        v.as_array()
            .into_iter()
            .flatten()
            .filter_map(text)
            .collect()
    };
    let num = |v: &Value| v.as_u64().map(|n| n as u32);
    const STATUSES: [Status; 7] = [
        Status::Passed,
        Status::Failed,
        Status::BudgetExceeded,
        Status::Unimplemented,
        Status::TypeMismatch,
        Status::Effectful,
        Status::Unchecked,
    ];
    const PROOFS: [ProofStatus; 7] = [
        ProofStatus::Proved,
        ProofStatus::Refuted,
        ProofStatus::Unknown,
        ProofStatus::Timeout,
        ProofStatus::NotAttempted,
        ProofStatus::NoSolver,
        ProofStatus::Vacuous,
    ];
    let proof = |p: &Value| {
        let callees = texts(&p["callees"]);
        Proof {
            status: PROOFS
                .into_iter()
                .find(|s| p["status"].as_str() == Some(s.as_str()))
                .unwrap_or(ProofStatus::Unknown),
            // A modular proof's method is `modular`, with any method other than smt in `by`.
            method: if callees.is_empty() {
                text(&p["method"])
            } else {
                text(&p["by"]).or_else(|| Some("smt".into()))
            },
            solver: text(&p["solver"]),
            assumptions: texts(&p["assumptions"]),
            reason: text(&p["reason"]),
            callees,
        }
    };
    CheckResult {
        property: text(&c["property"]).unwrap_or_default(),
        status: STATUSES
            .into_iter()
            .find(|s| c["status"].as_str() == Some(s.as_str()))
            .unwrap_or(Status::Unchecked),
        counterexample: c["counterexample"]
            .is_array()
            .then(|| texts(&c["counterexample"])),
        fault: text(&c["fault"]),
        seed: c["seed"]
            .as_str()
            .and_then(|s| s.parse().ok())
            .unwrap_or_default(),
        trials: num(&c["trials"]).unwrap_or_default(),
        discarded: num(&c["discarded"]),
        warnings: c["warnings"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|w| Warning {
                code: text(&w["code"]).unwrap_or_default(),
                message: text(&w["message"]).unwrap_or_default(),
            })
            .collect(),
        drifted: c["drifted"] == true,
        evidence: c["evidence"]
            .as_str()
            .map(|e| Evidence::from_parts(e, num(&c["bound"]), c["complete"] == true)),
        proof: c.get("proof").filter(|p| p.is_object()).map(proof),
    }
}

/// `view`'s lines (C6 spec §5.2): a `; KIND NAME : TYPE  #HASH8` header (a data type or effect
/// shows its head instead; without a type, ` : TYPE` is left out), the source, then the spec
/// with its checks and locks, a law's checks, an effect's or a handler's conformance rows
/// (`; conformances:` or `; conforms:`), the item's lock, a splice's expansion, the holes
/// (`; holes:`, each with its places in the source) and the notes marker. Every line that isn't
/// source begins with `;`.
pub fn view_lines(r: &ViewReport) -> Vec<String> {
    let i = &r.view.item;
    let mut out = vec![format!("; {}", item_head(i))];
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

/// An item as `view` and `context` head it: `KIND NAME : TYPE  #HASH8` (a data type or effect
/// shows its head instead; without a type, ` : TYPE` is left out).
fn item_head(i: &alang_store::Item) -> String {
    let head = match i.kind {
        Kind::Data => format!("data {}", i.type_text),
        // An effect's head already reads `effect NAME`.
        Kind::Effect => i.type_text.clone(),
        // An assumption, or a term with no current name, has no type to show.
        _ if i.type_text.is_empty() => format!("{} {}", i.kind.as_str(), i.name),
        _ => format!("{} {} : {}", i.kind.as_str(), i.name, i.type_text),
    };
    format!("{head}  #{}", i.hash.short())
}

/// Pushes `lines`, at most `CONTEXT_CAP` of them, then `... and N more`, as the `context` tool
/// caps its lists (W1a §2).
fn push_capped(out: &mut Vec<String>, lines: impl ExactSizeIterator<Item = String>) {
    let more = lines.len().saturating_sub(CONTEXT_CAP);
    out.extend(lines.take(CONTEXT_CAP));
    if more > 0 {
        out.push(format!("... and {more} more"));
    }
}

/// `context`'s lines (W1a §2): `KIND NAME : TYPE  #HASH`, `view`'s header without its `; `
/// (a data type or effect: its head); `todo: REASON`, `notes: N` (with ` (S stale)`) and
/// `holes: N` when there are any; `uses KIND NAME : TYPE  #HASH` per dependency; `used by KIND NAME` per dependent
/// (with `  (todo: REASON)`); then for a current definition, spec row or law `spec: STATUS`
/// with `  PROP: STATUS` per property (with `, proof: P` and `  [LOCK]`), `law NAME`,
/// `refines NAME` and `assume-total: current|stale` (with `, LOCK`); last `lock: STATE`, a
/// spec row's or law's own. Each list stops at `CONTEXT_CAP` entries.
pub fn context_lines(r: &ContextReport) -> Vec<String> {
    let c = &r.context;
    let mut out = vec![item_head(&c.item)];
    if let Some(t) = &c.todo {
        out.push(format!("todo: {t}"));
    }
    if c.notes > 0 {
        let mut s = format!("notes: {}", c.notes);
        if c.stale_notes > 0 {
            s.push_str(&format!(" ({} stale)", c.stale_notes));
        }
        out.push(s);
    }
    if c.holes > 0 {
        out.push(format!("holes: {}", c.holes));
    }
    push_capped(
        &mut out,
        c.dependencies
            .iter()
            .map(|i| format!("uses {}", item_head(i))),
    );
    push_capped(
        &mut out,
        c.dependents.iter().map(|d| {
            let mut s = format!("used by {} {}", d.kind.as_str(), d.name);
            if let Some(t) = &d.todo {
                s.push_str(&format!("  (todo: {t})"));
            }
            s
        }),
    );
    if alang_mcp::tools::shows_specs(c) {
        out.push(format!(
            "spec: {}",
            alang_mcp::tools::spec_status(&r.checks)
        ));
        push_capped(
            &mut out,
            r.checks.iter().map(|x| {
                let mut s = format!("  {}: {}", x.property, x.status.as_str());
                if let Some(p) = &x.proof {
                    s.push_str(&format!(", proof: {}", p.status.as_str()));
                }
                if let Some((_, Some(l))) = c.spec_rows.iter().find(|(n, _)| *n == x.property) {
                    s.push_str(&format!("  [{}]", l.as_str()));
                }
                s
            }),
        );
        push_capped(&mut out, c.laws.iter().map(|n| format!("law {n}")));
        push_capped(&mut out, c.refines.iter().map(|n| format!("refines {n}")));
        if let Some(a) = &c.assumption {
            let mut s = format!(
                "assume-total: {}",
                if a.stale { "stale" } else { "current" }
            );
            if let Some(l) = a.lock {
                s.push_str(&format!(", {}", l.as_str()));
            }
            out.push(s);
        }
    }
    if let Some(l) = c.lock {
        out.push(format!("lock: {}", l.as_str()));
    }
    out
}

/// `ls`'s lines (C6 spec §5.3): each item's line, then `  [CHECK]` for a spec property or law
/// with a cached status, then `  (notes: N)` when the name has notes.
/// A broad scope then lists each library namespace as `NAME  (N names)`, and a last line says what
/// was left out (DX1 §4).
pub fn ls_lines(r: &LsReport) -> Vec<String> {
    let mut out: Vec<String> = r
        .items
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
        .collect();
    out.extend(
        r.namespaces
            .iter()
            .map(|(n, c)| format!("{n}  ({c} names)")),
    );
    out.extend(r.hidden.line());
    out
}

/// `find`'s lines: each item's line; a docs match adds `  notes: #1 #2`, its matching notes.
/// Matching builtins follow, as `NAME : TYPE  (builtin)` (DX1 §3). A last line says what was left
/// out (DX1 §4).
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
        .chain(
            r.builtins
                .iter()
                .map(|(b, _)| format!("{} : {}  (builtin)", b.name, b.type_text)),
        )
        .chain(r.hidden.line())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_todo_entry_with_a_fix_prints_its_patch() {
        let t = TodoItem {
            kind: Kind::Term,
            name: "area".into(),
            reason: "resolve.unknown_ctor: unknown constructor `Square`".into(),
            holes: Vec::new(),
            fix: Some(alang_syntax::PatchFix {
                name: "area".into(),
                path: "area/body/fn-body".into(),
                source: "(match s ((Squares w) w))".into(),
                at: "4a3b810f2e4aeb11".into(),
            }),
        };
        assert_eq!(
            todo_lines(&t),
            vec![
                "todo term area: resolve.unknown_ctor: unknown constructor `Square`".to_string(),
                "  fix: patch area/body/fn-body with (match s ((Squares w) w)) (at 4a3b810f)"
                    .to_string(),
            ]
        );
    }

    #[test]
    fn a_todo_fix_on_a_later_member_keeps_its_index() {
        let t = TodoItem {
            kind: Kind::Term,
            name: "od".into(),
            reason: "resolve.unknown_ctor: unknown constructor `Square`".into(),
            holes: Vec::new(),
            fix: Some(alang_syntax::PatchFix {
                name: "od".into(),
                path: "od/body/fn-body".into(),
                source: "(f x)".into(),
                at: "4a3b810f2e4aeb11:1".into(),
            }),
        };
        assert_eq!(
            todo_lines(&t)[1],
            "  fix: patch od/body/fn-body with (f x) (at 4a3b810f:1)"
        );
    }

    #[test]
    fn a_todo_fix_reads_back_from_its_json() {
        let v = serde_json::json!({
            "moved": [],
            "todo": [{
                "kind": "term", "name": "area", "reason": "r",
                "fix": {"patch": {"name": "area", "path": "area/body", "source": "1", "at": "4a3b810f"}},
            }],
        });
        let fix = update_report_of(&v).updated.todo[0].fix.clone();
        assert_eq!(fix.map(|f| f.at), Some("4a3b810f".to_string()));
    }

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
                        old_type: None,
                        new_type: None,
                    },
                    Moved {
                        kind: Kind::Law,
                        name: "l".into(),
                        old: None,
                        new: at(0x01),
                        old_type: None,
                        new_type: None,
                    },
                ],
                todo: vec![TodoItem {
                    kind: Kind::Term,
                    name: "use-k".into(),
                    reason: "type changed".into(),
                    holes: Vec::new(),
                    fix: None,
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
            dry_run: false,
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
            namespaces: Vec::new(),
            hidden: Default::default(),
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

    /// `update`'s reply read back gives the lines the report itself gives, for every kind of
    /// line and check result `update_lines` prints (`redefine --commit`, D2c B14).
    #[test]
    fn an_update_reply_reads_back_to_its_lines() {
        use alang_check::{Evidence, Proof, ProofStatus, Status, Warning};
        use alang_mcp::tools::update_json;
        use alang_store::{Hash, Moved, Refinement, Span, Updated};
        let at = |b: u8, idx| MemberRef {
            hash: Hash([b; 32]),
            idx,
        };
        let check = |property: &str, status, evidence, proof| CheckResult {
            property: property.into(),
            status,
            counterexample: None,
            fault: None,
            seed: u64::MAX - 3,
            trials: 40,
            discarded: None,
            warnings: vec![],
            drifted: false,
            evidence,
            proof,
        };
        let proof = |status, method: Option<&str>, callees: &[&str], reason: Option<&str>| Proof {
            status,
            method: method.map(str::to_string),
            solver: Some("z3 5.4.1".into()),
            assumptions: vec!["h".into()],
            reason: reason.map(str::to_string),
            callees: callees.iter().map(|c| c.to_string()).collect(),
        };
        let mut failed = check(
            "k/up",
            Status::Failed,
            Some(Evidence::Exhaustive {
                bound: 3,
                complete: false,
            }),
            None,
        );
        failed.counterexample = Some(vec!["1".into(), "(list 2)".into()]);
        failed.fault = Some("eval.div_zero: division by zero".into());
        failed.drifted = true;
        failed.warnings = vec![Warning {
            code: "check.few".into(),
            message: "few trials".into(),
        }];
        let mut sampled = check("k/down", Status::Passed, Some(Evidence::Sampled), None);
        sampled.discarded = Some(5);
        let mut refuted = check(
            "k/eq",
            Status::Failed,
            Some(Evidence::Sampled),
            Some(proof(ProofStatus::Refuted, Some("smt"), &[], None)),
        );
        refuted.counterexample = Some(vec!["0".into()]);
        let mut r = UpdateReport {
            updated: Updated {
                moved: vec![
                    Moved {
                        kind: Kind::Term,
                        name: "k".into(),
                        old: Some(at(0xab, 0)),
                        new: at(0xcd, 2),
                        old_type: None,
                        new_type: None,
                    },
                    Moved {
                        kind: Kind::Law,
                        name: "l".into(),
                        old: None,
                        new: at(0x01, 0),
                        old_type: None,
                        new_type: None,
                    },
                ],
                todo: vec![TodoItem {
                    kind: Kind::Term,
                    name: "use-k".into(),
                    reason: "type.hole".into(),
                    holes: vec![HoleInfo {
                        label: "?1".into(),
                        number: 1,
                        name: None,
                        paths: vec!["use-k/body".into()],
                        spans: vec![Span {
                            start: 1,
                            end: 3,
                            line: 1,
                            column: 2,
                        }],
                        expected: "Int".into(),
                        effects: "[io]".into(),
                        locals: vec![("x".into(), "Int".into())],
                        candidates: vec!["x".into()],
                    }],
                    fix: None,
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
            checks: Ok(vec![
                failed,
                sampled,
                refuted,
                check("k/one", Status::Passed, Some(Evidence::Example), None),
                check(
                    "k/all",
                    Status::Passed,
                    Some(Evidence::Exhaustive {
                        bound: 4,
                        complete: true,
                    }),
                    None,
                ),
                check(
                    "k/ind",
                    Status::Passed,
                    Some(Evidence::Proved),
                    Some(proof(
                        ProofStatus::Proved,
                        Some("induction on xs"),
                        &["g", "h"],
                        Some("a note"),
                    )),
                ),
                check(
                    "k/smt",
                    Status::Passed,
                    Some(Evidence::Proved),
                    Some(proof(ProofStatus::Proved, Some("smt"), &[], None)),
                ),
                check(
                    "k/slow",
                    Status::Passed,
                    Some(Evidence::Sampled),
                    Some(proof(ProofStatus::Timeout, None, &[], Some("2000 ms"))),
                ),
                check("k/todo", Status::Unimplemented, None, None),
                check("k/fx", Status::Effectful, None, None),
                check("k/ty", Status::TypeMismatch, None, None),
                check("k/big", Status::BudgetExceeded, None, None),
                check("k/no", Status::Unchecked, None, None),
            ]),
            dry_run: false,
        };
        let lines = update_lines(&r);
        assert_eq!(lines.len(), 2 + 2 + 1 + 13 + 1, "{lines:#?}");
        assert_eq!(update_lines(&update_report_of(&update_json(&r))), lines);
        r.checks = Err("store.broken: boom".into());
        let lines = update_lines(&r);
        assert_eq!(update_lines(&update_report_of(&update_json(&r))), lines);
    }

    /// `context`'s lines: todo, counts, a dependent's todo, a capped list, a property's lock,
    /// the claim, and the name's own lock (W1a §2).
    #[test]
    fn context_lines_cap_lists_and_show_locks() {
        use alang_store::LockState::{Drifted, Locked};
        use alang_store::{Assumption, Dependent, MemberRef, NameContext};
        let at = MemberRef {
            hash: alang_store::Hash([0x2b; 32]),
            idx: 0,
        };
        let mut dependents: Vec<Dependent> = (0..CONTEXT_CAP + 2)
            .map(|n| Dependent {
                kind: Kind::Term,
                name: format!("u{n:02}"),
                at,
                todo: None,
            })
            .collect();
        dependents[0].todo = Some("type changed".into());
        let mut proved = failed("f/q");
        proved.status = alang_check::Status::Passed;
        proved.proof = Some(alang_check::Proof {
            status: alang_check::ProofStatus::Proved,
            method: Some("smt".into()),
            solver: Some("z3 5.4.1".into()),
            assumptions: vec![],
            reason: None,
            callees: vec![],
        });
        let r = ContextReport {
            context: NameContext {
                item: item(Kind::Term, "f", "(-> Int Int)", 2),
                current: true,
                todo: Some("hole".into()),
                dependencies: vec![item(Kind::Data, "List", "(List a)", 0)],
                dependents,
                notes: 2,
                stale_notes: 1,
                holes: 1,
                spec_rows: vec![("f/p".into(), Some(Locked)), ("f/q".into(), None)],
                laws: vec!["f-law".into()],
                refines: vec!["f-refines-g".into()],
                assumption: Some(Assumption {
                    name: "f".into(),
                    at,
                    stale: true,
                    lock: Some(Drifted),
                }),
                lock: None,
            },
            checks: vec![failed("f/p"), proved],
        };
        let lines = context_lines(&r);
        let head = [
            "term f : (-> Int Int)  #1a1a1a1a",
            "todo: hole",
            "notes: 2 (1 stale)",
            "holes: 1",
            "uses data (List a)  #1a1a1a1a",
            "used by term u00  (todo: type changed)",
        ];
        assert_eq!(lines[..head.len()], head, "{lines:#?}");
        let tail = [
            "used by term u49",
            "... and 2 more",
            "spec: failing",
            "  f/p: failed  [locked]",
            "  f/q: passed, proof: proved",
            "law f-law",
            "refines f-refines-g",
            "assume-total: stale, drifted",
        ];
        assert_eq!(lines[lines.len() - tail.len()..], tail, "{lines:#?}");
        assert_eq!(lines.len(), 5 + CONTEXT_CAP + 1 + 6, "{lines:#?}");
        let mut fresh = r.clone();
        fresh.context.stale_notes = 0;
        assert_eq!(context_lines(&fresh)[2], "notes: 2");
    }
}
