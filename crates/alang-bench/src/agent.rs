//! The agent: MCP config, the `claude` command line, and running it under turn and time caps.

use crate::proc::{Ended, run_capped};
use crate::score::count_lines;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

pub const PREAMBLE: &str = "You are working on an alang codebase through the `alang` MCP server's tools (mcp__alang__*). \
Use only those tools; no other tools are available. The image is already open. \
When the task is done, reply with one line saying so.\n\n";

fn absolute(p: &Path) -> PathBuf {
    std::path::absolute(p).unwrap_or_else(|_| p.to_path_buf())
}

/// `{"mcpServers":{"alang":{"command": alang, "args":["serve","--codebase", image]}}}`, both
/// paths absolute.
pub fn mcp_config(alang: &Path, image: &Path) -> Value {
    json!({"mcpServers": {"alang": {
        "command": absolute(alang).to_string_lossy(),
        "args": ["serve", "--codebase", absolute(image).to_string_lossy()],
    }}})
}

/// `--mcp-config`, `--tools` and `--allowedTools` are variadic in `claude`: each must be
/// followed by another flag (never by a positional), and the prompt must stay right after
/// `-p`, or claude would read it as one more value of the flag before it.
pub fn command_line(claude: &Path, prompt: &str, model: &str, config: &Path) -> Vec<String> {
    vec![
        claude.to_string_lossy().into_owned(),
        "-p".into(),
        format!("{PREAMBLE}{prompt}"),
        "--model".into(),
        model.into(),
        "--mcp-config".into(),
        config.to_string_lossy().into_owned(),
        "--strict-mcp-config".into(),
        "--setting-sources".into(),
        "project".into(),
        "--no-session-persistence".into(),
        "--tools".into(),
        String::new(),
        "--allowedTools".into(),
        "mcp__alang".into(),
        "--output-format".into(),
        "json".into(),
    ]
}

/// Variables that would make the agent look nested inside a Claude session. Only these
/// markers: other CLAUDE_CODE_* variables carry auth and provider settings
/// (CLAUDE_CODE_OAUTH_TOKEN, CLAUDE_CODE_USE_BEDROCK, ...) and must reach the agent.
pub fn is_claude_env(name: &str) -> bool {
    matches!(
        name,
        "CLAUDECODE" | "CLAUDE_CODE_ENTRYPOINT" | "CLAUDE_CODE_SSE_PORT"
    )
}

pub struct AgentRun {
    pub ended: Ended,
    pub wall: Duration,
}

/// Runs `argv` in `run_dir` (stdout → claude.json, stderr → claude.stderr). Stops it once the
/// image's interaction log holds more than `turns` lines, or after `limit`.
pub fn run_agent(
    argv: &[String],
    run_dir: &Path,
    task_id: &str,
    image: &Path,
    turns: u64,
    limit: Duration,
) -> std::io::Result<AgentRun> {
    let (prog, rest) = argv
        .split_first()
        .ok_or_else(|| std::io::Error::other("empty command line"))?;
    let mut cmd = Command::new(prog);
    for (k, _) in std::env::vars_os() {
        if k.to_str().is_some_and(is_claude_env) {
            cmd.env_remove(&k);
        }
    }
    cmd.args(rest)
        .current_dir(run_dir)
        .env("ALANG_BENCH_TASK", task_id)
        .stdin(Stdio::null())
        .stdout(std::fs::File::create(run_dir.join("claude.json"))?)
        .stderr(std::fs::File::create(run_dir.join("claude.stderr"))?);
    let log = alang_mcp::log::path(image);
    let (ended, wall) = run_capped(&mut cmd, limit, &mut || {
        let text = std::fs::read_to_string(&log).unwrap_or_default();
        (count_lines(&text) > turns).then(|| "turn_cap".to_string())
    })?;
    Ok(AgentRun { ended, wall })
}

/// POSIX shell quoting, for printing a command line.
pub fn shell_quote(argv: &[String]) -> String {
    argv.iter()
        .map(|a| {
            if !a.is_empty()
                && a.chars()
                    .all(|c| c.is_ascii_alphanumeric() || "-_./=:,@+%".contains(c))
            {
                a.clone()
            } else {
                format!("'{}'", a.replace('\'', r"'\''"))
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn command_line_is_exact() {
        let v = command_line(
            Path::new("/bin/claude"),
            "do it",
            "sonnet",
            Path::new("/r/mcp.json"),
        );
        assert_eq!(
            v,
            [
                "/bin/claude",
                "-p",
                &format!("{PREAMBLE}do it"),
                "--model",
                "sonnet",
                "--mcp-config",
                "/r/mcp.json",
                "--strict-mcp-config",
                "--setting-sources",
                "project",
                "--no-session-persistence",
                "--tools",
                "",
                "--allowedTools",
                "mcp__alang",
                "--output-format",
                "json",
            ]
        );
    }

    #[test]
    fn mcp_config_shape() {
        let c = mcp_config(Path::new("/x/alang"), Path::new("/r/code.db"));
        assert_eq!(
            c,
            json!({"mcpServers": {"alang": {
                "command": "/x/alang",
                "args": ["serve", "--codebase", "/r/code.db"],
            }}})
        );
    }

    #[test]
    fn claude_env_is_filtered() {
        for n in [
            "CLAUDECODE",
            "CLAUDE_CODE_ENTRYPOINT",
            "CLAUDE_CODE_SSE_PORT",
        ] {
            assert!(is_claude_env(n), "{n}");
        }
        for n in [
            "CLAUDE",
            "CLAUDECODE_X",
            "ANTHROPIC_API_KEY",
            "PATH",
            "CLAUDE_CONFIG_DIR",
            // auth and provider settings must reach the agent
            "CLAUDE_CODE_OAUTH_TOKEN",
            "CLAUDE_CODE_USE_BEDROCK",
            "CLAUDE_CODE_USE_VERTEX",
        ] {
            assert!(!is_claude_env(n), "{n}");
        }
    }

    #[test]
    fn quoting() {
        let v: Vec<String> = ["a", "", "it's x", "--k=v"].map(String::from).to_vec();
        assert_eq!(shell_quote(&v), r"a '' 'it'\''s x' --k=v");
    }
}
