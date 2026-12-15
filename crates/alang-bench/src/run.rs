//! The per-task × run loop.

use crate::agent::{command_line, mcp_config, run_agent, shell_quote};
use crate::args::RunArgs;
use crate::image::{Base, apply, base_image, clear_log, fresh_image, locate_alang, run_checks};
use crate::proc::Ended;
use crate::report::RunResult;
use crate::score::{Metrics, score};
use crate::task::{Task, load_all};
use std::path::Path;
use std::time::Duration;

pub fn run_all(a: &RunArgs) -> Result<Vec<RunResult>, String> {
    let tasks = load_all(&a.tasks_dir, &a.tasks)?;
    if a.dry_run {
        for t in &tasks {
            let argv = command_line(&a.claude, &t.prompt, &a.model, Path::new("<run>/mcp.json"));
            println!("{}: {}", t.id, shell_quote(&argv));
        }
        return Ok(Vec::new());
    }
    let alang = locate_alang(a.alang.as_deref())?;
    let base = base_image()?;
    let mut out = Vec::new();
    for t in &tasks {
        for run in 1..=a.runs {
            out.push(run_one(a, &alang, &base, t, run)?);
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

fn run_one(
    a: &RunArgs,
    alang: &Path,
    base: &Base,
    t: &Task,
    run: u32,
) -> Result<RunResult, String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let result = attempt(a, alang, base, t, run, dir.path());
    if let Some(keep) = &a.keep {
        let dest = keep.join(format!("{}-{run}", t.id));
        copy_dir(dir.path(), &dest).map_err(|e| format!("keep {}: {e}", dest.display()))?;
    }
    result
}

fn attempt(
    a: &RunArgs,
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
    if let Err(e) = apply(alang, &image, dir, &t.setup) {
        return Ok(failed(t, run, format!("setup_failed: {e}")));
    }
    clear_log(&image);
    let config = dir.join("mcp.json");
    std::fs::write(&config, mcp_config(alang, &image).to_string()).map_err(|e| e.to_string())?;
    let argv = command_line(&a.claude, &t.prompt, &a.model, &config);
    let limit = Duration::from_secs(a.timeout_secs);
    let agent = match run_agent(&argv, dir, &t.id, &image, a.turns, limit) {
        Ok(r) => r,
        Err(e) => return Ok(failed(t, run, format!("spawn_failed: {e}"))),
    };
    // Scored before the checkers run: their CLI evals must not count.
    let log = std::fs::read_to_string(alang_mcp::log::path(&image)).unwrap_or_default();
    let metrics = score(&log);
    let checks = run_checks(alang, &image, dir, &t.checks);
    let cause = match &agent.ended {
        Ended::TimedOut => Some("time_cap".to_string()),
        Ended::Stopped(c) => Some(c.clone()),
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
fn copy_dir(src: &Path, dest: &Path) -> std::io::Result<()> {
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
