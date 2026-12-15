//! Run results, summaries, JSON and markdown reports, and `compare`.

use crate::args::RunArgs;
use crate::score::Metrics;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct RunResult {
    pub task: String,
    pub run: u32,
    pub completed: bool,
    /// None iff completed; else "checks_failed" | "turn_cap" | "time_cap" |
    /// "claude_exit:<code>" | "setup_failed: …" | "spawn_failed: …"
    pub cause: Option<String>,
    pub checks_passed: usize,
    pub checks_total: usize,
    pub check_failures: Vec<String>,
    pub metrics: Metrics,
    pub wall_ms: u64,
}

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq)]
pub struct Summary {
    /// Scored runs: every run except harness failures.
    pub runs: u32,
    pub completed: u32,
    pub completed_rate: f64,
    pub median_tool_calls: f64,
    pub median_errors_per_call: f64,
    pub median_retry_loops: f64,
    pub median_reply_bytes: f64,
    pub median_wall_ms: f64,
    /// Top 5 by count, then name.
    pub top_error_codes: Vec<(String, u64)>,
    /// Runs the harness failed (`setup_failed`, `spawn_failed`): not in `runs`, the rate or
    /// the medians. Absent in older reports.
    #[serde(default)]
    pub harness_failures: u32,
}

/// The harness, not the agent, failed this run.
pub fn is_harness_failure(r: &RunResult) -> bool {
    r.cause
        .as_deref()
        .is_some_and(|c| c.starts_with("setup_failed") || c.starts_with("spawn_failed"))
}

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq)]
pub struct TaskReport {
    pub task: String,
    pub summary: Summary,
    pub runs: Vec<RunResult>,
}

#[derive(Serialize, Deserialize, Debug, Clone, PartialEq)]
pub struct Report {
    pub date: String,
    pub model: String,
    pub runs_per_task: u32,
    pub turns: u64,
    pub timeout_secs: u64,
    pub overall: Summary,
    pub tasks: Vec<TaskReport>,
}

/// 0 for empty; the mean of the two middles for an even count.
pub fn median(xs: &mut [f64]) -> f64 {
    if xs.is_empty() {
        return 0.0;
    }
    xs.sort_by(|a, b| a.total_cmp(b));
    let n = xs.len();
    if n % 2 == 1 {
        xs[n / 2]
    } else {
        (xs[n / 2 - 1] + xs[n / 2]) / 2.0
    }
}

pub fn summarize(all: &[RunResult]) -> Summary {
    let runs: Vec<&RunResult> = all.iter().filter(|r| !is_harness_failure(r)).collect();
    let runs = &runs[..];
    let med =
        |f: &dyn Fn(&RunResult) -> f64| median(&mut runs.iter().map(|r| f(r)).collect::<Vec<_>>());
    let completed = runs.iter().filter(|r| r.completed).count() as u32;
    let mut codes: BTreeMap<String, u64> = BTreeMap::new();
    for r in runs {
        for (k, n) in &r.metrics.error_codes {
            *codes.entry(k.clone()).or_default() += n;
        }
    }
    let mut top: Vec<(String, u64)> = codes.into_iter().collect();
    top.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    top.truncate(5);
    Summary {
        runs: runs.len() as u32,
        completed,
        completed_rate: if runs.is_empty() {
            0.0
        } else {
            f64::from(completed) / runs.len() as f64
        },
        median_tool_calls: med(&|r| r.metrics.tool_calls as f64),
        median_errors_per_call: med(&|r| r.metrics.errors_per_call),
        median_retry_loops: med(&|r| r.metrics.retry_loops as f64),
        median_reply_bytes: med(&|r| r.metrics.reply_bytes as f64),
        median_wall_ms: med(&|r| r.wall_ms as f64),
        top_error_codes: top,
        harness_failures: (all.len() - runs.len()) as u32,
    }
}

/// Tasks in id order; `overall` is over all runs.
pub fn build(model: &str, a: &RunArgs, date: &str, runs: Vec<RunResult>) -> Report {
    let overall = summarize(&runs);
    let mut by_task: BTreeMap<String, Vec<RunResult>> = BTreeMap::new();
    for r in runs {
        by_task.entry(r.task.clone()).or_default().push(r);
    }
    Report {
        date: date.to_string(),
        model: model.to_string(),
        runs_per_task: a.runs,
        turns: a.turns,
        timeout_secs: a.timeout_secs,
        overall,
        tasks: by_task
            .into_iter()
            .map(|(task, runs)| TaskReport {
                task,
                summary: summarize(&runs),
                runs,
            })
            .collect(),
    }
}

fn row(name: &str, s: &Summary) -> String {
    let top: Vec<String> = s
        .top_error_codes
        .iter()
        .take(3)
        .map(|(c, n)| format!("{c}×{n}"))
        .collect();
    format!(
        "| {name} | {}/{} | {} | {} | {:.2} | {} | {:.1} | {:.1} | {} |\n",
        s.completed,
        s.runs,
        s.harness_failures,
        s.median_tool_calls,
        s.median_errors_per_call,
        s.median_retry_loops,
        s.median_reply_bytes / 1024.0,
        s.median_wall_ms / 1000.0,
        top.join(", ")
    )
}

pub fn markdown(r: &Report) -> String {
    let mut m = format!(
        "# alang BM1 — {}, {} ({} runs/task, turn cap {}, time cap {}s)\n\n",
        r.model, r.date, r.runs_per_task, r.turns, r.timeout_secs
    );
    m.push_str("| task | completed | harness failures | calls | errors/call | retry loops | reply KB | wall s | top errors |\n");
    m.push_str("|---|---|---|---|---|---|---|---|---|\n");
    for t in &r.tasks {
        m.push_str(&row(&t.task, &t.summary));
    }
    m.push_str(&row("**overall**", &r.overall));
    m.push_str("\nHarness failures (setup_failed, spawn_failed) are left out of completed and the medians.\n");
    m
}

fn sanitize(model: &str) -> String {
    model
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-') {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn suffixed(stem: &str, n: u32) -> String {
    if n == 1 {
        stem.to_string()
    } else {
        format!("{stem}-{n}")
    }
}

fn create_new(p: &Path) -> std::io::Result<std::fs::File> {
    std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(p)
}

/// Creates `out/<date>-<model>[-N].partial.jsonl` fresh (never an existing file, so a
/// leftover from a crashed run or a concurrent run is left alone) for appending finished runs.
pub fn open_partial(
    out: &Path,
    date: &str,
    model: &str,
) -> std::io::Result<(PathBuf, std::fs::File)> {
    std::fs::create_dir_all(out)?;
    let stem = format!("{date}-{}", sanitize(model));
    for n in 1.. {
        let p = out.join(format!("{}.partial.jsonl", suffixed(&stem, n)));
        match create_new(&p) {
            Ok(f) => return Ok((p, f)),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e),
        }
    }
    unreachable!()
}

/// Writes `out/<date>-<model>.json` and `.md` (suffix -2, -3 … if taken); creates `out`.
pub fn write(r: &Report, out: &Path) -> Result<(PathBuf, PathBuf), String> {
    use std::io::Write;
    let io = |p: &Path, e: std::io::Error| format!("write {}: {e}", p.display());
    std::fs::create_dir_all(out).map_err(|e| format!("create {}: {e}", out.display()))?;
    let stem = format!("{}-{}", r.date, sanitize(&r.model));
    let text = serde_json::to_string_pretty(r).map_err(|e| e.to_string())?;
    for n in 1.. {
        let s = suffixed(&stem, n);
        let (jp, mp) = (out.join(format!("{s}.json")), out.join(format!("{s}.md")));
        let mut jf = match create_new(&jp) {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(io(&jp, e)),
        };
        let mut mf = match create_new(&mp) {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                drop(jf);
                let _ = std::fs::remove_file(&jp);
                continue;
            }
            Err(e) => return Err(io(&mp, e)),
        };
        jf.write_all(text.as_bytes()).map_err(|e| io(&jp, e))?;
        mf.write_all(markdown(r).as_bytes())
            .map_err(|e| io(&mp, e))?;
        return Ok((jp, mp));
    }
    unreachable!()
}

fn metrics(s: &Summary) -> [(&'static str, f64); 7] {
    [
        ("harness_failures", f64::from(s.harness_failures)),
        ("completed_rate", s.completed_rate),
        ("median_tool_calls", s.median_tool_calls),
        ("median_errors_per_call", s.median_errors_per_call),
        ("median_retry_loops", s.median_retry_loops),
        ("median_reply_bytes", s.median_reply_bytes),
        ("median_wall_ms", s.median_wall_ms),
    ]
}

fn diff_lines(scope: &str, a: &Summary, b: &Summary, out: &mut String) {
    for ((name, x), (_, y)) in metrics(a).into_iter().zip(metrics(b)) {
        out.push_str(&format!(
            "{scope}.{name}: {x:.2} -> {y:.2} ({:+.2})\n",
            y - x
        ));
    }
}

pub fn compare(a: &Report, b: &Report) -> String {
    let mut out = format!("A: {} {}  B: {} {}\n", a.model, a.date, b.model, b.date);
    diff_lines("overall", &a.overall, &b.overall, &mut out);
    for ta in &a.tasks {
        if let Some(tb) = b.tasks.iter().find(|t| t.task == ta.task) {
            diff_lines(&ta.task, &ta.summary, &tb.summary, &mut out);
        }
    }
    for (label, x, y) in [("A", a, b), ("B", b, a)] {
        let only: Vec<&str> = x
            .tasks
            .iter()
            .filter(|t| !y.tasks.iter().any(|u| u.task == t.task))
            .map(|t| t.task.as_str())
            .collect();
        if !only.is_empty() {
            out.push_str(&format!("only in {label}: {}\n", only.join(", ")));
        }
    }
    out
}

/// Days since 1970-01-01 to (year, month, day) (Howard Hinnant's civil_from_days).
fn civil(days: i64) -> (i64, u32, u32) {
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
    let y = yoe + era * 400 + i64::from(m <= 2);
    (y, m, d)
}

pub fn today_utc() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs() as i64);
    let (y, m, d) = civil(secs.div_euclid(86_400));
    format!("{y:04}-{m:02}-{d:02}")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rr(task: &str, completed: bool, calls: u64, wall: u64, codes: &[(&str, u64)]) -> RunResult {
        RunResult {
            task: task.into(),
            run: 1,
            completed,
            cause: (!completed).then(|| "checks_failed".to_string()),
            checks_passed: 0,
            checks_total: 1,
            check_failures: vec![],
            metrics: Metrics {
                tool_calls: calls,
                error_calls: 0,
                errors_per_call: 0.5,
                error_codes: codes.iter().map(|(k, n)| (k.to_string(), *n)).collect(),
                retry_loops: 1,
                reply_bytes: 2048,
                clients: vec![],
            },
            wall_ms: wall,
        }
    }

    #[test]
    fn medians() {
        assert_eq!(median(&mut []), 0.0);
        assert_eq!(median(&mut [3.0, 1.0, 2.0]), 2.0);
        assert_eq!(median(&mut [4.0, 1.0, 2.0, 3.0]), 2.5);
    }

    #[test]
    fn summary_of_three() {
        let runs = [
            rr("t", true, 4, 1000, &[("b", 2), ("a", 2), ("z", 5)]),
            rr("t", false, 10, 3000, &[("a", 1), ("c", 1)]),
            rr("t", true, 6, 2000, &[]),
        ];
        let s = summarize(&runs);
        assert_eq!((s.runs, s.completed), (3, 2));
        assert!((s.completed_rate - 2.0 / 3.0).abs() < 1e-9);
        assert_eq!(s.median_tool_calls, 6.0);
        assert_eq!(s.median_wall_ms, 2000.0);
        let want = [("z", 5), ("a", 3), ("b", 2), ("c", 1)];
        let want: Vec<(String, u64)> = want.iter().map(|(k, n)| (k.to_string(), *n)).collect();
        assert_eq!(s.top_error_codes, want);
    }

    #[test]
    fn harness_failures_are_apart() {
        let mut setup = rr("t", false, 0, 50, &[]);
        setup.cause = Some("setup_failed: step x".into());
        let mut spawn = rr("t", false, 0, 50, &[]);
        spawn.cause = Some("spawn_failed: no claude".into());
        let runs = [
            rr("t", true, 4, 1000, &[]),
            rr("t", false, 8, 3000, &[]),
            setup,
            spawn,
        ];
        let s = summarize(&runs);
        assert_eq!((s.runs, s.completed, s.harness_failures), (2, 1, 2));
        assert_eq!(s.completed_rate, 0.5);
        assert_eq!(s.median_tool_calls, 6.0);
        assert_eq!(s.median_wall_ms, 2000.0);
        let all_bad = summarize(&runs[2..]);
        assert_eq!((all_bad.runs, all_bad.harness_failures), (0, 2));
        assert_eq!(all_bad.completed_rate, 0.0);
        // older reports have no harness_failures
        let mut v = serde_json::to_value(&s).unwrap();
        v.as_object_mut().unwrap().remove("harness_failures");
        let old: Summary = serde_json::from_value(v).unwrap();
        assert_eq!(old.harness_failures, 0);
        let r = build("m", &RunArgs::default(), "2026-12-15", runs.to_vec());
        let md = markdown(&r);
        assert!(md.contains("| t | 1/2 | 2 |"), "{md}");
        let clean = build("m", &RunArgs::default(), "2026-12-15", runs[..2].to_vec());
        let c = compare(&clean, &r);
        assert!(
            c.contains("overall.harness_failures: 0.00 -> 2.00 (+2.00)"),
            "{c}"
        );
        assert!(
            c.contains("overall.completed_rate: 0.50 -> 0.50 (+0.00)"),
            "{c}"
        );
    }

    #[test]
    fn dates() {
        assert_eq!(civil(0), (1970, 1, 1));
        assert_eq!(civil(19723), (2024, 1, 1));
        let t = today_utc();
        let b = t.as_bytes();
        assert!(t.len() == 10 && b[4] == b'-' && b[7] == b'-', "{t}");
        assert!(t.chars().filter(|c| *c != '-').all(|c| c.is_ascii_digit()));
    }

    fn report(model: &str, rate_runs: &[(&str, bool)]) -> Report {
        let runs = rate_runs
            .iter()
            .map(|(t, c)| rr(t, *c, 5, 1000, &[("x", 1)]))
            .collect();
        build(model, &RunArgs::default(), "2026-12-15", runs)
    }

    #[test]
    fn write_avoids_overwriting() {
        let dir = tempfile::tempdir().unwrap();
        let r = report("my/model", &[("t", true)]);
        let (j1, m1) = write(&r, dir.path()).unwrap();
        assert!(j1.ends_with("2026-12-15-my_model.json") && m1.exists());
        let (j2, _) = write(&r, dir.path()).unwrap();
        assert!(j2.ends_with("2026-12-15-my_model-2.json"), "{j2:?}");
        assert!(dir.path().join("2026-12-15-my_model-2.md").exists());
        let (p1, _f1) = open_partial(dir.path(), "2026-12-15", "my/model").unwrap();
        let (p2, _f2) = open_partial(dir.path(), "2026-12-15", "my/model").unwrap();
        assert!(p1.ends_with("2026-12-15-my_model.partial.jsonl"), "{p1:?}");
        assert!(
            p2.ends_with("2026-12-15-my_model-2.partial.jsonl"),
            "{p2:?}"
        );
        let back: Report = serde_json::from_str(&std::fs::read_to_string(j1).unwrap()).unwrap();
        assert_eq!(back, r);
    }

    #[test]
    fn markdown_has_header_and_overall() {
        let md = markdown(&report("m", &[("t", true), ("t", false)]));
        assert!(
            md.starts_with("# alang BM1 — m, 2026-12-15 (3 runs/task, turn cap 60, time cap 900s)"),
            "{md}"
        );
        assert!(md.contains("| t | 1/2 | 0 |"), "{md}");
        assert!(md.contains("| **overall** | 1/2 | 0 |"), "{md}");
    }

    #[test]
    fn compare_reports() {
        let a = report("m", &[("t1", true), ("t1", false)]);
        let b = report("m", &[("t1", true), ("t1", true), ("t2", true)]);
        let c = compare(&a, &b);
        assert!(
            c.contains("overall.completed_rate: 0.50 -> 1.00 (+0.50)"),
            "{c}"
        );
        assert!(c.contains("only in B: t2"), "{c}");
        assert!(!c.contains("only in A"), "{c}");
        assert!(compare(&a, &a).contains("(+0.00)"));
    }
}
