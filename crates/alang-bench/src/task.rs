//! Task loading: prompt.md, check.al, setup, solution, files/.

use std::fs;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, PartialEq)]
pub enum Step {
    File {
        cmd: String,
        path: PathBuf,
    },
    Args {
        cmd: String,
        args: Vec<String>,
        path: PathBuf,
    },
}

#[derive(Debug, Clone)]
pub struct Task {
    pub id: String,
    pub dir: PathBuf,
    pub prompt: String,
    pub checks: Vec<String>,
    pub setup: Vec<Step>,
    pub solution: Vec<Step>,
    pub files: Option<PathBuf>,
}

fn read(path: &Path) -> Result<String, String> {
    fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

pub fn load_all(dir: &Path, filter: &[String]) -> Result<Vec<Task>, String> {
    let mut ids: Vec<String> = fs::read_dir(dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .filter_map(|e| e.ok())
        .filter(|e| e.path().is_dir())
        .filter_map(|e| e.file_name().into_string().ok())
        .collect();
    ids.sort();
    for f in filter {
        if !ids.contains(f) {
            return Err(format!("unknown task {f}"));
        }
    }
    ids.iter()
        .filter(|id| filter.is_empty() || filter.contains(id))
        .map(|id| load(&dir.join(id)))
        .collect()
}

pub fn load(dir: &Path) -> Result<Task, String> {
    let id = dir
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| format!("{}: bad task dir", dir.display()))?
        .to_string();
    let prompt = read(&dir.join("prompt.md"))?;
    let checks =
        split_forms(&read(&dir.join("check.al"))?).map_err(|e| format!("check.al: {e}"))?;
    if dir.join("setup").is_dir() && dir.join("setup.al").is_file() {
        return Err(format!("{}: both setup/ and setup.al exist", dir.display()));
    }
    let setup = if dir.join("setup").is_dir() {
        steps(&dir.join("setup"))?
    } else if dir.join("setup.al").is_file() {
        vec![Step::File {
            cmd: "define".into(),
            path: dir.join("setup.al"),
        }]
    } else {
        Vec::new()
    };
    let solution = if dir.join("solution").is_dir() {
        steps(&dir.join("solution"))?
    } else {
        Vec::new()
    };
    let files = Some(dir.join("files")).filter(|p| p.is_dir());
    Ok(Task {
        id,
        dir: dir.to_path_buf(),
        prompt,
        checks,
        setup,
        solution,
        files,
    })
}

/// `NN-<cmd>.al` runs `alang <cmd> --codebase IMG <file>`; `NN-<cmd>.args` runs it with the
/// file's whitespace-separated words (`{dir}`: the run dir, `{task}`: the task dir; see
/// `image::apply`). Files sort lexicographically by name, so zero-pad NN
/// (01, 02, ... 10). Dotfiles and other extensions are ignored.
pub fn steps(dir: &Path) -> Result<Vec<Step>, String> {
    let mut paths: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.is_file())
        .collect();
    paths.sort();
    let mut out = Vec::new();
    for p in paths {
        let name = p
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default()
            .to_string();
        if name.starts_with('.') {
            continue;
        }
        let Some((stem, ext)) = name
            .rsplit_once('.')
            .filter(|(_, e)| matches!(*e, "al" | "args"))
        else {
            continue;
        };
        let cmd = stem
            .split_once('-')
            .filter(|(n, c)| {
                !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) && !c.is_empty()
            })
            .map(|(_, c)| c.to_string())
            .ok_or_else(|| {
                format!(
                    "{}: step name must be NN-<cmd> with NN ASCII digits",
                    p.display()
                )
            })?;
        if ext == "al" {
            out.push(Step::File { cmd, path: p });
        } else {
            let args = read(&p)?.split_whitespace().map(String::from).collect();
            out.push(Step::Args { cmd, args, path: p });
        }
    }
    Ok(out)
}

/// Top-level s-expressions as source text. Skips whitespace and `;` comments outside strings.
pub fn split_forms(src: &str) -> Result<Vec<String>, String> {
    let b = src.as_bytes();
    let (mut i, mut forms) = (0, Vec::new());
    while i < b.len() {
        match b[i] {
            c if c.is_ascii_whitespace() => i += 1,
            b';' => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'(' => {
                let start = i;
                let mut depth = 0usize;
                while i < b.len() {
                    match b[i] {
                        b'"' => {
                            i += 1;
                            while i < b.len() && b[i] != b'"' {
                                if b[i] == b'\\' {
                                    i += 1;
                                }
                                i += 1;
                            }
                            if i >= b.len() {
                                return Err(format!("unterminated string from offset {start}"));
                            }
                        }
                        b';' => {
                            while i < b.len() && b[i] != b'\n' {
                                i += 1;
                            }
                            continue;
                        }
                        b'#' if b.get(i + 1) == Some(&b'\\') => {
                            // char literal #\c: the next char is verbatim
                            i += 2;
                            while i + 1 < b.len() && (b[i + 1] & 0xC0) == 0x80 {
                                i += 1;
                            }
                        }
                        b'(' => depth += 1,
                        b')' => {
                            depth -= 1;
                            if depth == 0 {
                                i += 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                    i += 1;
                }
                if depth != 0 {
                    return Err(format!("unbalanced parens from offset {start}"));
                }
                forms.push(src[start..i].to_string());
            }
            _ => return Err(format!("expected a form at offset {i}")),
        }
    }
    Ok(forms)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splits_forms_comments_and_strings() {
        let s = "; c\n(eq 1 1)\n  (eq \"a)\" \"a)\") ; tail\n(f (g ;x\n 1))";
        assert_eq!(
            split_forms(s).unwrap(),
            vec!["(eq 1 1)", "(eq \"a)\" \"a)\")", "(f (g ;x\n 1))"]
        );
    }

    #[test]
    fn char_literals_do_not_count() {
        let s = "(f #\\( #\\) #\\\" #\\;)(g)";
        assert_eq!(
            split_forms(s).unwrap(),
            vec!["(f #\\( #\\) #\\\" #\\;)", "(g)"]
        );
        assert!(
            split_forms("(f \"abc)")
                .unwrap_err()
                .contains("unterminated string")
        );
    }

    #[test]
    fn step_files_rules() {
        let t = tempfile::TempDir::new().unwrap();
        let d = t.path();
        for f in [
            ".DS_Store",
            "01-define.al.swp",
            "x~",
            ".01-define.al",
            "02-lib.args",
        ] {
            fs::write(d.join(f), "a b").unwrap();
        }
        fs::write(d.join("01-define.al"), "(x)").unwrap();
        let s = steps(d).unwrap();
        assert_eq!(s.len(), 2);
        fs::write(d.join("ab-define.al"), "").unwrap();
        assert!(steps(d).unwrap_err().contains("NN-<cmd>"));
        fs::remove_file(d.join("ab-define.al")).unwrap();
        fs::write(d.join("03define.al"), "").unwrap();
        assert!(steps(d).is_err());
    }

    #[test]
    fn setup_dir_and_file_conflict() {
        let t = tempfile::TempDir::new().unwrap();
        let d = t.path().join("t");
        w(&d, "prompt.md", "p");
        w(&d, "check.al", "(a)");
        w(&d, "setup/01-define.al", "(x)");
        w(&d, "setup.al", "(x)");
        assert!(load(&d).unwrap_err().contains("both setup/"));
    }

    #[test]
    fn unbalanced_is_an_error() {
        assert!(split_forms("(eq 1").is_err());
        assert!(split_forms(")").is_err());
        assert!(
            split_forms("true")
                .unwrap_err()
                .contains("expected a form at offset 0")
        );
    }

    fn w(d: &Path, rel: &str, s: &str) {
        let p = d.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, s).unwrap();
    }

    #[test]
    fn loads_a_task_dir() {
        let t = tempfile::TempDir::new().unwrap();
        let d = t.path().join("t1");
        w(&d, "prompt.md", "do it");
        w(&d, "check.al", "(eq 1 1)\n(eq 2 2)");
        w(&d, "setup.al", "(def x 1)");
        w(&d, "solution/02-lib.args", "add  {dir}/foo\nbar");
        w(&d, "solution/01-define.al", "(def y 2)");
        w(&d, "files/a.txt", "x");
        let task = load(&d).unwrap();
        assert_eq!(task.id, "t1");
        assert_eq!(task.prompt, "do it");
        assert_eq!(task.checks.len(), 2);
        assert_eq!(
            task.setup,
            vec![Step::File {
                cmd: "define".into(),
                path: d.join("setup.al")
            }]
        );
        assert_eq!(
            task.solution,
            vec![
                Step::File {
                    cmd: "define".into(),
                    path: d.join("solution/01-define.al")
                },
                Step::Args {
                    cmd: "lib".into(),
                    args: vec!["add".into(), "{dir}/foo".into(), "bar".into()],
                    path: d.join("solution/02-lib.args"),
                },
            ]
        );
        assert_eq!(task.files, Some(d.join("files")));
    }

    #[test]
    fn setup_dir_wins_and_files_optional() {
        let t = tempfile::TempDir::new().unwrap();
        let d = t.path().join("t");
        w(&d, "prompt.md", "p");
        w(&d, "check.al", "(a)");
        w(&d, "setup/01-define.al", "(x)");
        let task = load(&d).unwrap();
        assert_eq!(task.setup.len(), 1);
        assert!(task.files.is_none() && task.solution.is_empty());
    }

    #[test]
    fn missing_prompt_or_check_is_an_error() {
        let t = tempfile::TempDir::new().unwrap();
        let d = t.path().join("t");
        w(&d, "check.al", "(a)");
        assert!(load(&d).is_err());
        let d2 = t.path().join("u");
        w(&d2, "prompt.md", "p");
        assert!(load(&d2).is_err());
        w(&d2, "check.al", "true");
        assert!(
            load(&d2)
                .unwrap_err()
                .contains("check.al: expected a form at offset 0")
        );
    }

    #[test]
    fn filter_selects_and_rejects_unknown() {
        let t = tempfile::TempDir::new().unwrap();
        for id in ["b", "a", "c"] {
            w(&t.path().join(id), "prompt.md", "p");
            w(&t.path().join(id), "check.al", "(a)");
        }
        let ids = |f: &[&str]| {
            let f: Vec<String> = f.iter().map(|s| s.to_string()).collect();
            load_all(t.path(), &f).map(|v| v.into_iter().map(|t| t.id).collect::<Vec<_>>())
        };
        assert_eq!(ids(&[]).unwrap(), vec!["a", "b", "c"]);
        assert_eq!(ids(&["c", "a"]).unwrap(), vec!["a", "c"]);
        assert!(ids(&["zz"]).unwrap_err().contains("zz"));
    }
}
