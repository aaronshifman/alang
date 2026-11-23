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

/// Appends one JSON line per tool call to `<dir>/interactions.jsonl`. Logging failures are
/// ignored (the agent's request must not fail because the log could not be written).
pub fn record(dir: &Path, tool: &str, input: &Value, reply: &Reply, millis: u128) {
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
        "tool": tool,
        "input": bounded(input),
        "result": result,
        "errors": errors,
        "duration_ms": millis as u64,
    });
    let Ok(mut f) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(dir.join(FILE))
    else {
        return;
    };
    let _ = writeln!(f, "{line}");
}
