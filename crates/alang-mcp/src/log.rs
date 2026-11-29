//! The interaction log: one JSON line per tool call, in a file named after the codebase file.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::{Value, json};

use crate::worker::Reply;

/// The interaction log of the image at `codebase`: `<file name>.interactions.jsonl` beside it
/// (R13: images sharing a directory don't share a log).
pub fn path(codebase: &Path) -> PathBuf {
    let mut name = codebase.file_name().unwrap_or_default().to_os_string();
    name.push(".interactions.jsonl");
    codebase.with_file_name(name)
}

/// A result or input whose JSON is longer than this many bytes is logged as `{"truncated": LEN}`.
pub const MAX_RESULT: usize = 64 * 1024;

/// `v`, or `{"truncated": LEN}` if its JSON is longer than [`MAX_RESULT`] bytes.
fn bounded(v: &Value) -> Value {
    let len = v.to_string().len();
    if len > MAX_RESULT {
        json!({ "truncated": len })
    } else {
        v.clone()
    }
}

/// One writer at a time: lines from concurrent runs never interleave (C5 plan, A8).
static WRITE: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Appends one JSON line per tool call to the file `log` (see [`path`]), when its reply is final.
/// `seq` is the call's arrival number (C5 plan, A8): lines are in completion order. Logging
/// failures are ignored (the agent's request must not fail because the log could not be
/// written). `redacted`: the call's run read an env var, so its result is logged as
/// `{"redacted": "env-var"}` (F1 spec §6); the reply itself is not changed.
pub fn record(
    log: &Path,
    seq: u64,
    tool: &str,
    input: &Value,
    reply: &Reply,
    millis: u128,
    redacted: bool,
) {
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis())
        .unwrap_or(0);
    let (result, errors) = match reply {
        Ok(_) if redacted => (json!({ "redacted": "env-var" }), Vec::new()),
        Ok(v) => (bounded(v), Vec::new()),
        Err(ds) => (Value::Null, ds.iter().map(|d| d.code.clone()).collect()),
    };
    let line = json!({
        "ts": ts as u64,
        "seq": seq,
        "tool": tool,
        "input": bounded(input),
        "result": result,
        "errors": errors,
        "duration_ms": millis as u64,
    });
    let mut text = line.to_string();
    text.push('\n');
    let _g = WRITE.lock().unwrap_or_else(|e| e.into_inner());
    let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(log)
    else {
        return;
    };
    let _ = f.write_all(text.as_bytes());
}
