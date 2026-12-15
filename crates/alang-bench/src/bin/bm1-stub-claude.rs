//! Test stub for `claude -p`: replays a scripted sequence of tool calls against the MCP server
//! named in `--mcp-config`. Script: `$BM1_STUB_DIR/$ALANG_BENCH_TASK.json`, shaped
//! `{"steps":[{"tool":"define","args":{…}} | {"sleep_ms":N}], "exit_code":0}`; a missing file
//! means no steps.

use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::process::{ChildStdin, Command, Stdio};
use std::time::Duration;

fn die(msg: String) -> ! {
    eprintln!("bm1-stub-claude: {msg}");
    std::process::exit(2);
}

fn send(stdin: &mut ChildStdin, msg: &Value) {
    writeln!(stdin, "{msg}").unwrap_or_else(|e| die(format!("write: {e}")));
    stdin.flush().unwrap_or_else(|e| die(format!("flush: {e}")));
}

/// Reads lines until the reply with `id` (a message with that id and a `result` or `error`),
/// skipping notifications and requests from the server.
fn reply(lines: &mut impl Iterator<Item = std::io::Result<String>>, id: u64) -> Value {
    for line in lines {
        let line = line.unwrap_or_else(|e| die(format!("read: {e}")));
        let Ok(msg) = serde_json::from_str::<Value>(&line) else {
            continue;
        };
        if msg.get("id") == Some(&json!(id))
            && (msg.get("result").is_some() || msg.get("error").is_some())
        {
            return msg;
        }
    }
    die(format!("server closed before replying to id {id}"))
}

fn main() {
    let argv: Vec<String> = std::env::args().collect();
    let config = argv
        .iter()
        .position(|a| a == "--mcp-config")
        .and_then(|i| argv.get(i + 1))
        .unwrap_or_else(|| die("no --mcp-config".into()));
    let config: Value = serde_json::from_str(
        &std::fs::read_to_string(config).unwrap_or_else(|e| die(format!("{config}: {e}"))),
    )
    .unwrap_or_else(|e| die(format!("config: {e}")));

    let script: Value = match (
        std::env::var_os("BM1_STUB_DIR"),
        std::env::var("ALANG_BENCH_TASK"),
    ) {
        (Some(dir), Ok(task)) => {
            let p = std::path::Path::new(&dir).join(format!("{task}.json"));
            match std::fs::read_to_string(&p) {
                Ok(s) => serde_json::from_str(&s)
                    .unwrap_or_else(|e| die(format!("{}: {e}", p.display()))),
                Err(_) => json!({}),
            }
        }
        _ => json!({}),
    };
    let steps = script["steps"].as_array().cloned().unwrap_or_default();
    let exit_code = script["exit_code"].as_i64().unwrap_or(0) as i32;

    let server = &config["mcpServers"]["alang"];
    let command = server["command"]
        .as_str()
        .unwrap_or_else(|| die("config has no mcpServers.alang.command".into()));
    let args: Vec<&str> = server["args"]
        .as_array()
        .map(|a| a.iter().filter_map(Value::as_str).collect())
        .unwrap_or_default();
    let mut child = Command::new(command)
        .args(&args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .unwrap_or_else(|e| die(format!("spawn {command}: {e}")));
    let mut stdin = child.stdin.take().unwrap();
    let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();

    send(
        &mut stdin,
        &json!({"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {
            "protocolVersion": "2025-06-18",
            "capabilities": {},
            "clientInfo": {"name": "bm1-stub", "version": "1"},
        }}),
    );
    let init = reply(&mut lines, 0);
    if let Some(err) = init.get("error") {
        die(format!("initialize failed: {err}"));
    }
    send(
        &mut stdin,
        &json!({"jsonrpc": "2.0", "method": "notifications/initialized"}),
    );

    let mut id = 0;
    let mut calls = 0;
    for step in &steps {
        if let Some(ms) = step["sleep_ms"].as_u64() {
            std::thread::sleep(Duration::from_millis(ms));
            continue;
        }
        let Some(tool) = step["tool"].as_str() else {
            die(format!("bad step {step}"));
        };
        id += 1;
        calls += 1;
        let args = step.get("args").cloned().unwrap_or_else(|| json!({}));
        send(
            &mut stdin,
            &json!({"jsonrpc": "2.0", "id": id, "method": "tools/call",
                    "params": {"name": tool, "arguments": args}}),
        );
        reply(&mut lines, id);
    }

    drop(stdin);
    let _ = child.wait();
    println!(
        "{}",
        json!({"type": "result", "subtype": "success", "is_error": false,
               "num_turns": calls, "result": "stub done"})
    );
    std::process::exit(exit_code);
}
