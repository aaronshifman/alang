//! Hand-rolled flag parsing (no clap, as alang-cli does).

use std::path::PathBuf;

#[derive(Debug, Clone, PartialEq)]
pub struct RunArgs {
    pub model: String,
    pub runs: u32,
    pub tasks: Vec<String>,
    pub claude: PathBuf,
    pub alang: Option<PathBuf>,
    pub tasks_dir: PathBuf,
    pub out: PathBuf,
    pub turns: u64,
    pub timeout_secs: u64,
    pub keep: Option<PathBuf>,
    pub dry_run: bool,
}

impl Default for RunArgs {
    fn default() -> Self {
        RunArgs {
            model: "sonnet".into(),
            runs: 3,
            tasks: Vec::new(),
            claude: "claude".into(),
            alang: None,
            tasks_dir: "bench/tasks".into(),
            out: "bench/results".into(),
            turns: 60,
            timeout_secs: 900,
            keep: None,
            dry_run: false,
        }
    }
}

#[derive(Debug, PartialEq)]
pub enum Command {
    Run(RunArgs),
    Compare(PathBuf, PathBuf),
    Help,
}

fn value<'a>(it: &mut std::slice::Iter<'a, String>, flag: &str) -> Result<&'a String, String> {
    it.next().ok_or_else(|| format!("{flag} needs a value"))
}

fn number<T: std::str::FromStr + PartialOrd + Default>(s: &str, flag: &str) -> Result<T, String> {
    match s.parse::<T>() {
        Ok(n) if n > T::default() => Ok(n),
        _ => Err(format!("{flag} needs a positive number, got {s}")),
    }
}

pub fn parse(args: &[String]) -> Result<Command, String> {
    if args.first().map(String::as_str) == Some("compare") {
        return match &args[1..] {
            [a, b] => Ok(Command::Compare(a.into(), b.into())),
            _ => Err("compare needs exactly two report files".into()),
        };
    }
    let mut r = RunArgs::default();
    // `run` is the default command and may be spelled out.
    let args = args.strip_prefix(&["run".to_string()]).unwrap_or(args);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "-h" | "--help" => return Ok(Command::Help),
            "--model" => {
                r.model = value(&mut it, a)?.clone();
                if r.model.trim().is_empty() {
                    return Err("--model needs a non-empty name".into());
                }
            }
            "--runs" => r.runs = number(value(&mut it, a)?, a)?,
            "--tasks" => {
                r.tasks = value(&mut it, a)?
                    .split(',')
                    .filter(|s| !s.is_empty())
                    .map(String::from)
                    .collect();
                if r.tasks.is_empty() {
                    return Err("--tasks needs at least one task id".into());
                }
            }
            "--claude" => r.claude = value(&mut it, a)?.into(),
            "--alang" => r.alang = Some(value(&mut it, a)?.into()),
            "--tasks-dir" => r.tasks_dir = value(&mut it, a)?.into(),
            "--out" => r.out = value(&mut it, a)?.into(),
            "--turns" => r.turns = number(value(&mut it, a)?, a)?,
            "--timeout" => r.timeout_secs = number(value(&mut it, a)?, a)?,
            "--keep" => r.keep = Some(value(&mut it, a)?.into()),
            "--dry-run" => r.dry_run = true,
            other if other.starts_with('-') => return Err(format!("unknown flag {other}")),
            other => return Err(format!("unexpected argument {other}")),
        }
    }
    Ok(Command::Run(r))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(a: &[&str]) -> Result<Command, String> {
        parse(&a.iter().map(|s| s.to_string()).collect::<Vec<_>>())
    }

    #[test]
    fn empty_model_is_rejected() {
        assert!(p(&["--model", ""]).is_err());
        assert!(p(&["--model", "  "]).is_err());
    }

    #[test]
    fn compare_takes_two_files() {
        assert_eq!(
            p(&["compare", "a.json", "b.json"]),
            Ok(Command::Compare("a.json".into(), "b.json".into()))
        );
        assert!(p(&["compare", "a.json"]).is_err());
    }

    #[test]
    fn empty_is_defaults() {
        assert_eq!(p(&[]), Ok(Command::Run(RunArgs::default())));
        let d = RunArgs::default();
        assert_eq!(
            (d.model.as_str(), d.runs, d.turns, d.timeout_secs),
            ("sonnet", 3, 60, 900)
        );
    }

    #[test]
    fn flags_parse() {
        let Ok(Command::Run(r)) = p(&[
            "--runs",
            "2",
            "--tasks",
            "x,y",
            "--model",
            "opus",
            "--keep",
            "k",
            "--dry-run",
            "--alang",
            "/a",
            "--turns",
            "5",
            "--timeout",
            "7",
            "--claude",
            "c",
            "--tasks-dir",
            "t",
            "--out",
            "o",
        ]) else {
            panic!()
        };
        assert_eq!(r.runs, 2);
        assert_eq!(r.tasks, vec!["x", "y"]);
        assert_eq!(r.model, "opus");
        assert_eq!(r.keep, Some("k".into()));
        assert!(r.dry_run);
        assert_eq!((r.turns, r.timeout_secs), (5, 7));
        assert_eq!(r.alang, Some("/a".into()));
    }

    #[test]
    fn bad_input_is_an_error() {
        assert_eq!(p(&["--x"]), Err("unknown flag --x".into()));
        assert!(p(&["--runs", "0"]).is_err());
        assert!(p(&["--runs", "abc"]).is_err());
        assert!(p(&["--runs"]).is_err());
        assert!(p(&["stray"]).is_err());
        assert!(p(&["--tasks", ""]).is_err());
        assert!(p(&["--tasks", ","]).is_err());
    }

    #[test]
    fn run_may_be_spelled_out() {
        assert_eq!(p(&["run"]), Ok(Command::Run(RunArgs::default())));
        let Ok(Command::Run(r)) = p(&["run", "--runs", "2"]) else {
            panic!()
        };
        assert_eq!(r.runs, 2);
        assert!(p(&["--runs", "2", "run"]).is_err());
    }

    #[test]
    fn help() {
        assert_eq!(p(&["-h"]), Ok(Command::Help));
        assert_eq!(p(&["--help"]), Ok(Command::Help));
    }
}
