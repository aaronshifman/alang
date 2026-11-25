//! The interaction log: one JSON line per tool call, next to the codebase file.

use std::io::Write;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::{Value, json};

use crate::worker::Reply;

/// The log's file name, in the codebase file's directory.
pub const FILE: &str = "interactions.jsonl";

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

/// Appends one JSON line per tool call to `<dir>/interactions.jsonl`, when its reply is final.
/// `seq` is the call's arrival number (C5 plan, A8): lines are in completion order. Logging
/// failures are ignored (the agent's request must not fail because the log could not be
/// written).
pub fn record(dir: &Path, seq: u64, tool: &str, input: &Value, reply: &Reply, millis: u128) {
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis())
        .unwrap_or(0);
    let (result, errors) = match reply {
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
        .open(dir.join(FILE))
    else {
        return;
    };
    let _ = f.write_all(text.as_bytes());
}
