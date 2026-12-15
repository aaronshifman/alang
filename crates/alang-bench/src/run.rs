//! The per-task × run loop.

use crate::agent::{command_line, mcp_config, run_agent, shell_quote};
use crate::args::RunArgs;
use crate::image::{Base, apply, base_image, clear_log, fresh_image, locate_alang, run_checks};
use crate::proc::Ended;
use crate::report::RunResult;
use crate::score::{Metrics, count_lines, score};
use crate::task::{Task, load_all};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// A tool path usable from any cwd: one with a path separator is made absolute (canonical
/// when it exists); a bare name is left for PATH lookup.
pub fn tool_path(p: &Path) -> PathBuf {
    if p.components().count() <= 1 && !p.is_absolute() {
        return p.to_path_buf();
    }
    std::fs::canonicalize(p)
        .or_else(|_| std::path::absolute(p))
        .unwrap_or_else(|_| p.to_path_buf())
}

/// Runs every task `a.runs` times, calling `each` as each run finishes. Only failures that
/// affect the whole invocation (loading tasks, locating alang, the base image) are `Err`; a
/// run's own failure is its result's `cause`.
pub fn run_all(a: &RunArgs, each: &mut dyn FnMut(&RunResult)) -> Result<Vec<RunResult>, String> {
    // absolute, since setup steps run with cwd = each run's dir
    let tasks_dir = std::fs::canonicalize(&a.tasks_dir)
        .map_err(|e| format!("tasks dir {}: {e}", a.tasks_dir.display()))?;
    let tasks = load_all(&tasks_dir, &a.tasks)?;
    let claude = tool_path(&a.claude);
    if a.dry_run {
        for t in &tasks {
            let argv = command_line(&claude, &t.prompt, &a.model, Path::new("<run>/mcp.json"));
            println!("{}: {}", t.id, shell_quote(&argv));
        }
        return Ok(Vec::new());
    }
    let alang = tool_path(&locate_alang(a.alang.as_deref())?);
    let base = base_image()?;
    let mut out = Vec::new();
    for t in &tasks {
        for run in 1..=a.runs {
            let r = run_one(a, &claude, &alang, &base, t, run);
            each(&r);
            out.push(r);
        }
    }
    Ok(out)
}

fn failed(t: &Task, run: u32, cause: String) -> RunResult {
    RunResult {
        task: t.id.clone(),
        run,
        completed: false,
        cause: Some(cause),
        checks_passed: 0,
        checks_total: t.checks.len(),
        check_failures: Vec::new(),
        metrics: Metrics::default(),
        wall_ms: 0,
    }
}

fn run_one(a: &RunArgs, claude: &Path, alang: &Path, base: &Base, t: &Task, run: u32) -> RunResult {
    let dir = match tempfile::tempdir() {
        Ok(d) => d,
        Err(e) => return failed(t, run, format!("setup_failed: run dir: {e}")),
    };
    let result = attempt(a, claude, alang, base, t, run, dir.path())
        .unwrap_or_else(|e| failed(t, run, format!("setup_failed: {e}")));
    if let Some(keep) = &a.keep {
        let dest = keep.join(format!("{}-{run}", t.id));
        if let Err(e) = copy_dir(dir.path(), &dest) {
            eprintln!("alang-bench: warning: keep {}: {e}", dest.display());
        }
    }
    result
}

/// Err is a setup failure (the caller turns it into a `setup_failed` result).
fn attempt(
    a: &RunArgs,
    claude: &Path,
    alang: &Path,
    base: &Base,
    t: &Task,
    run: u32,
    dir: &Path,
) -> Result<RunResult, String> {
    if let Some(files) = &t.files {
        copy_dir(files, dir).map_err(|e| format!("copy files/: {e}"))?;
    }
    let image = fresh_image(base, dir)?;
    apply(alang, &image, dir, &t.dir, &t.setup)?;
    clear_log(&image);
    let config = dir.join("mcp.json");
    std::fs::write(&config, mcp_config(alang, &image).to_string())
        .map_err(|e| format!("write mcp.json: {e}"))?;
    let argv = command_line(claude, &t.prompt, &a.model, &config);
    let limit = Duration::from_secs(a.timeout_secs);
    let agent = match run_agent(&argv, dir, &t.id, &image, a.turns, limit) {
        Ok(r) => r,
        Err(e) => return Ok(failed(t, run, format!("spawn_failed: {e}"))),
    };
    // Scored before the checkers run: their CLI evals must not count.
    let log = std::fs::read_to_string(alang_mcp::log::path(&image)).unwrap_or_default();
    let metrics = score(&log);
    // Calls made between the last tick and the agent's exit still count toward the cap.
    let over_cap = count_lines(&log) > a.turns;
    let checks = run_checks(alang, &image, dir, &t.checks);
    let cause = match &agent.ended {
        Ended::TimedOut => Some("time_cap".to_string()),
        Ended::Stopped(c) => Some(c.clone()),
        Ended::Exited(_) if over_cap => Some("turn_cap".to_string()),
        Ended::Exited(s) if !s.success() => Some(format!(
            "claude_exit:{}",
            s.code().map_or("signal".to_string(), |c| c.to_string())
        )),
        Ended::Exited(_) if checks.passed < checks.total => Some("checks_failed".to_string()),
        Ended::Exited(_) => None,
    };
    Ok(RunResult {
        task: t.id.clone(),
        run,
        completed: cause.is_none(),
        cause,
        checks_passed: checks.passed,
        checks_total: checks.total,
        check_failures: checks.failures,
        metrics,
        wall_ms: agent.wall.as_millis() as u64,
    })
}

/// Copies the contents of `src` into `dest` (created if missing), recursively.
pub fn copy_dir(src: &Path, dest: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(dest)?;
    for e in std::fs::read_dir(src)? {
        let e = e?;
        let to = dest.join(e.file_name());
        if e.file_type()?.is_dir() {
            copy_dir(&e.path(), &to)?;
        } else {
            std::fs::copy(e.path(), to)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tool_paths() {
        assert_eq!(tool_path(Path::new("claude")), Path::new("claude"));
        let rel = tool_path(Path::new("./nope/alang"));
        assert!(rel.is_absolute(), "{rel:?}");
        assert!(rel.ends_with("nope/alang"));
        assert_eq!(
            tool_path(Path::new("/nonexistent")),
            Path::new("/nonexistent")
        );
    }
}
