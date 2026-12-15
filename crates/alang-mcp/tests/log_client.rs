//! Every interactions.jsonl line names the MCP client (`clientInfo`) and the connection
//! (`session`) it came from (BM1 spec §5); a call through no MCP connection logs `null`s.

use std::path::{Path, PathBuf};
use std::time::Duration;

use alang_mcp::{AlangServer, Worker, tools};
use rmcp::{
    RoleClient, ServiceExt,
    model::{CallToolRequestParams, ClientCapabilities, ClientConfig, Implementation},
    service::RunningService,
};
use serde_json::{Value, json};

type Client = RunningService<RoleClient, ClientConfig>;

/// The bound on any one connect or call (tests never wait unboundedly).
const LIMIT: Duration = Duration::from_secs(30);

/// An rmcp client named `name`/`version`, connected in-process to a server on `worker`.
async fn connect(worker: Worker, name: &str, version: &str) -> Client {
    let (server_io, client_io) = tokio::io::duplex(1 << 16);
    tokio::spawn(async move {
        let s = AlangServer::new(worker).serve(server_io).await.unwrap();
        let _ = s.waiting().await;
    });
    let config = ClientConfig::new(
        ClientCapabilities::default(),
        Implementation::new(name, version),
    );
    tokio::time::timeout(LIMIT, config.serve(client_io))
        .await
        .expect("connect timed out")
        .unwrap()
}

async fn call(client: &Client, tool: &str, args: Value) {
    let args = args.as_object().unwrap().clone();
    let request =
        client.call_tool(CallToolRequestParams::new(tool.to_string()).with_arguments(args));
    let r = tokio::time::timeout(LIMIT, request)
        .await
        .unwrap_or_else(|_| panic!("{tool}: timed out"))
        .unwrap_or_else(|e| panic!("{tool}: {e:?}"));
    assert_ne!(r.is_error, Some(true), "{tool}: {r:?}");
}

fn image(dir: &tempfile::TempDir) -> PathBuf {
    dir.path().join("code.db")
}

fn tempdir() -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix("alang-mcp-log-client-")
        .tempdir()
        .unwrap()
}

fn read_log(image: &Path) -> Vec<Value> {
    let text = std::fs::read_to_string(alang_mcp::log::path(image)).unwrap();
    text.lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect()
}

#[tokio::test(flavor = "multi_thread")]
async fn log_lines_carry_client_and_session() {
    let dir = tempdir();
    let worker = Worker::open(image(&dir)).unwrap();
    let client = connect(worker, "bm1-test", "9.9").await;
    call(&client, "ls", json!({})).await;
    call(&client, "eval", json!({"expr": "(+ 1 2)"})).await;
    let lines = read_log(&image(&dir));
    assert_eq!(lines.len(), 2);
    for l in &lines {
        assert_eq!(l["client"], json!({"name": "bm1-test", "version": "9.9"}));
        assert!(l["session"].as_str().is_some_and(|s| !s.is_empty()), "{l}");
    }
    assert_eq!(lines[0]["session"], lines[1]["session"]);
}

#[tokio::test(flavor = "multi_thread")]
async fn each_connection_has_its_own_session() {
    let dir = tempdir();
    let worker = Worker::open(image(&dir)).unwrap();
    let a = connect(worker.clone(), "client-a", "1").await;
    let b = connect(worker, "client-b", "2").await;
    call(&a, "ls", json!({})).await;
    call(&b, "ls", json!({})).await;
    let lines = read_log(&image(&dir));
    assert_eq!(lines.len(), 2);
    assert_eq!(lines[0]["client"]["name"], "client-a");
    assert_eq!(lines[1]["client"]["name"], "client-b");
    assert!(lines[0]["session"].is_string());
    assert!(lines[1]["session"].is_string());
    assert_ne!(lines[0]["session"], lines[1]["session"]);
}

#[test]
fn a_call_without_a_peer_logs_null_client_and_session() {
    let dir = tempdir();
    let worker = Worker::open(image(&dir)).unwrap();
    worker
        .call_blocking(|st| tools::dispatch(st, "ls", json!({})))
        .unwrap();
    let lines = read_log(&image(&dir));
    assert_eq!(lines.len(), 1);
    let line = &lines[0];
    assert!(line.get("client").is_some(), "{line}");
    assert_eq!(line["client"], Value::Null);
    assert!(line.get("session").is_some(), "{line}");
    assert_eq!(line["session"], Value::Null);
}

#[tokio::test(flavor = "multi_thread")]
async fn a_direct_call_after_an_mcp_call_logs_nulls() {
    let dir = tempdir();
    let worker = Worker::open(image(&dir)).unwrap();
    let client = connect(worker.clone(), "bm1-test", "9.9").await;
    call(&client, "ls", json!({})).await;
    let direct = tokio::task::spawn_blocking(move || {
        worker.call_blocking(|st| tools::dispatch(st, "ls", json!({})))
    });
    tokio::time::timeout(LIMIT, direct)
        .await
        .expect("direct call timed out")
        .unwrap()
        .unwrap();
    let lines = read_log(&image(&dir));
    assert_eq!(lines.len(), 2);
    assert_eq!(lines[0]["client"]["name"], "bm1-test");
    assert!(lines[0]["session"].is_string());
    assert_eq!(lines[1]["client"], Value::Null, "{}", lines[1]);
    assert_eq!(lines[1]["session"], Value::Null, "{}", lines[1]);
}
