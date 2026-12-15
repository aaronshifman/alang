use crate::proc::{Ended, run_capped};
use crate::task::Step;
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;
use tempfile::TempDir;

/// `explicit`; else `alang` beside the running executable; else `alang` on PATH.
pub fn locate_alang(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        return if p.exists() {
            Ok(p.to_path_buf())
        } else {
            Err(format!("alang binary {} does not exist", p.display()))
        };
    }
    if let Some(p) = std::env::current_exe()
        .ok()
        .and_then(|e| e.parent().map(|d| d.join("alang")))
        && p.exists()
    {
        return Ok(p);
    }
    if let Some(path) = std::env::var_os("PATH") {
        for d in std::env::split_paths(&path) {
            let p = d.join("alang");
            if p.is_file() {
                return Ok(p);
            }
        }
    }
    Err("no alang binary: pass --alang PATH, or build it beside alang-bench".into())
}

/// One std image per invocation, copied for each run.
pub struct Base {
    _dir: TempDir,
    file: PathBuf,
}

pub fn base_image() -> Result<Base, String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let file = dir.path().join("code.db");
    {
        let mut c = Codebase::open(&file).map_err(|d| format!("open base image: {d:?}"))?;
        c.install(&std_bundle(), None, BUILTIN)
            .map_err(|d| format!("install std: {d:?}"))?;
    }
    Ok(Base { _dir: dir, file })
}

/// The files that make up the image at `image`: it and any sidecar sharing its name prefix,
/// except its interaction log.
pub fn sidecars(image: &Path) -> Result<Vec<String>, String> {
    let name = image.file_name().unwrap().to_string_lossy().into_owned();
    let log = alang_mcp::log::path(image);
    let log = log.file_name().unwrap().to_string_lossy();
    let mut out = vec![];
    for e in std::fs::read_dir(image.parent().unwrap()).map_err(|e| e.to_string())? {
        let n = e
            .map_err(|e| e.to_string())?
            .file_name()
            .to_string_lossy()
            .into_owned();
        if n.starts_with(&name) && n != log {
            out.push(n);
        }
    }
    out.sort();
    Ok(out)
}

/// Copies the base image (and its sidecars, not its log) to `run_dir/code.db`.
pub fn fresh_image(base: &Base, run_dir: &Path) -> Result<PathBuf, String> {
    let src_dir = base.file.parent().unwrap();
    for n in sidecars(&base.file)? {
        std::fs::copy(src_dir.join(&n), run_dir.join(&n)).map_err(|e| format!("copy {n}: {e}"))?;
    }
    Ok(run_dir.join(base.file.file_name().unwrap()))
}

fn finish(
    mut cmd: Command,
    cap: Duration,
    scratch: &Path,
) -> Result<(Option<std::process::ExitStatus>, String, String), String> {
    let (out, err) = (scratch.join("out"), scratch.join("err"));
    cmd.stdin(Stdio::null())
        .stdout(std::fs::File::create(&out).map_err(|e| e.to_string())?)
        .stderr(std::fs::File::create(&err).map_err(|e| e.to_string())?);
    let (ended, _) = run_capped(&mut cmd, cap, &mut || None).map_err(|e| e.to_string())?;
    let read =
        |p: &Path| String::from_utf8_lossy(&std::fs::read(p).unwrap_or_default()).into_owned();
    let status = match ended {
        Ended::Exited(s) => Some(s),
        _ => None,
    };
    Ok((status, read(&out), read(&err)))
}

/// Runs each step against `image` with cwd `run_dir`; Err names the step and its stderr.
/// In `.args` words, `{dir}` is the run dir and `{task}` the task dir, so a step can name a
/// source file kept in the task (e.g. `shop.price {task}/setup/price.src`), out of the
/// agent's sight.
pub fn apply(alang: &Path, image: &Path, run_dir: &Path, steps: &[Step]) -> Result<(), String> {
    let dir = run_dir.to_string_lossy();
    for step in steps {
        let (cmd_name, tail, label) = match step {
            Step::File { cmd, path } => (
                cmd,
                vec![path.to_string_lossy().into_owned()],
                path.display().to_string(),
            ),
            Step::Args { cmd, args, path } => {
                // the task dir: the step file sits in its setup/ or solution/
                let task = path
                    .parent()
                    .and_then(Path::parent)
                    .unwrap_or(Path::new("."))
                    .to_string_lossy();
                (
                    cmd,
                    args.iter()
                        .map(|a| a.replace("{dir}", &dir).replace("{task}", &task))
                        .collect(),
                    path.display().to_string(),
                )
            }
        };
        let mut cmd = Command::new(alang);
        cmd.arg(cmd_name)
            .arg("--codebase")
            .arg(image)
            .args(&tail)
            .current_dir(run_dir)
            .env("ALANG_CHECK_TIME_MS", "60000");
        let scratch = tempfile::tempdir().map_err(|e| e.to_string())?;
        let (status, out, err) = finish(cmd, Duration::from_secs(120), scratch.path())?;
        match status {
            Some(s) if s.success() => {}
            Some(_) => {
                return Err(format!(
                    "setup step {label} failed: {}",
                    summary(&err, &out)
                ));
            }
            None => return Err(format!("setup step {label} timed out after 120 s")),
        }
    }
    Ok(())
}

/// Removes whatever interaction log setup left beside the image.
pub fn clear_log(image: &Path) {
    let _ = std::fs::remove_file(alang_mcp::log::path(image));
}

#[derive(Debug)]
pub struct CheckOutcome {
    pub passed: usize,
    pub total: usize,
    /// `FORM => stdout/stderr summary`
    pub failures: Vec<String>,
}

/// A check passes iff `alang eval` exits 0 and prints exactly `true : Bool`.
pub fn run_checks(alang: &Path, image: &Path, run_dir: &Path, checks: &[String]) -> CheckOutcome {
    let mut out = CheckOutcome {
        passed: 0,
        total: checks.len(),
        failures: vec![],
    };
    for form in checks {
        let mut cmd = Command::new(alang);
        cmd.arg("eval")
            .arg("--codebase")
            .arg(image)
            .arg(form)
            .current_dir(run_dir);
        let result = tempfile::tempdir()
            .map_err(|e| e.to_string())
            .and_then(|s| finish(cmd, Duration::from_secs(60), s.path()));
        let why = match result {
            Ok((Some(s), stdout, _)) if s.success() && stdout.trim() == "true : Bool" => {
                out.passed += 1;
                continue;
            }
            Ok((Some(s), stdout, stderr)) => {
                format!(
                    "exit {}: {} {}",
                    s.code().unwrap_or(-1),
                    stdout.trim(),
                    stderr.trim()
                )
            }
            Ok((None, ..)) => "timed out after 60 s".to_string(),
            Err(e) => e,
        };
        let why: String = why.trim().chars().take(300).collect();
        out.failures.push(format!("{form} => {why}"));
    }
    out
}

/// stderr and stdout, trimmed, joined with " | ", capped at 300 chars.
fn summary(err: &str, out: &str) -> String {
    let parts: Vec<&str> = [err.trim(), out.trim()]
        .into_iter()
        .filter(|s| !s.is_empty())
        .collect();
    parts.join(" | ").chars().take(300).collect()
}
