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

/// Who is calling (BM1 spec §5): the MCP client's `clientInfo` and a per-connection id.
/// Both are `None` (logged `null`) for a call that came through no MCP connection.
#[derive(Clone, Debug, Default)]
pub struct Meta {
    pub session: Option<String>,
    /// `{"name", "version"}` from the initialize request's `clientInfo`.
    pub client: Option<Value>,
}

/// A fresh session id, `s-PID-TIME-N` (pid and creation time in nanoseconds, in hex; N a per-process
/// counter): unique within a process by the counter, and across processes by pid and time.
pub fn new_session() -> String {
    static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let t = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0);
    format!("s-{:x}-{t:x}-{n}", std::process::id())
}

/// One writer at a time: lines from concurrent runs never interleave (C5 plan, A8).
static WRITE: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Appends one JSON line per tool call to the file `log` (see [`path`]), when its reply is final.
/// `seq` is the call's arrival number (C5 plan, A8): lines are in completion order. Logging
/// failures are ignored (the agent's request must not fail because the log could not be
/// written). `redacted`: the call's run read an env var, so its result is logged as
/// `{"redacted": "env-var"}` (F1 spec §6); the reply itself is not changed. `meta` names the
/// caller: the line's `session` and `client`, `null` for a call through no MCP connection (BM1).
/// An error line also has `diagnostics`, the full diagnostics (DX1).
#[allow(clippy::too_many_arguments)]
pub fn record(
    log: &Path,
    seq: u64,
    tool: &str,
    input: &Value,
    reply: &Reply,
    millis: u128,
    redacted: bool,
    meta: &Meta,
) {
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis())
        .unwrap_or(0);
    let (result, errors, diagnostics) = match reply {
        Ok(_) if redacted => (json!({ "redacted": "env-var" }), Vec::new(), None),
        Ok(v) => (bounded(v), Vec::new(), None),
        Err(ds) => (
            Value::Null,
            ds.iter().map(|d| d.code.clone()).collect(),
            // Each diagnostic as the agent got it: message, hint, fix (DX1 §5).
            Some(bounded(&serde_json::to_value(ds).unwrap_or(Value::Null))),
        ),
    };
    let mut line = json!({
        "ts": ts as u64,
        "seq": seq,
        "tool": tool,
        "input": bounded(input),
        "result": result,
        "errors": errors,
        "duration_ms": millis as u64,
        "session": meta.session,
        "client": meta.client,
    });
    if let Some(d) = diagnostics {
        line["diagnostics"] = d;
    }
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
