//! Scoring of `interactions.jsonl`: calls, errors, retry loops, reply sizes.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use serde_json::Value;

#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
pub struct Metrics {
    pub tool_calls: u64,
    pub error_calls: u64,
    pub errors_per_call: f64,
    pub error_codes: BTreeMap<String, u64>,
    pub retry_loops: u64,
    pub reply_bytes: u64,
    pub clients: Vec<String>,
}

fn parsed(log_text: &str) -> Vec<Value> {
    let mut order: Vec<Value> = Vec::new();
    let mut lines: Vec<(usize, Value)> = Vec::new();
    for v in log_text
        .lines()
        .filter_map(|l| serde_json::from_str::<Value>(l).ok())
        .filter(Value::is_object)
    {
        let idx = match order.iter().position(|s| *s == v["session"]) {
            Some(i) => i,
            None => {
                order.push(v["session"].clone());
                order.len() - 1
            }
        };
        lines.push((idx, v));
    }
    lines.sort_by_key(|(i, v)| (*i, v["seq"].as_u64().unwrap_or(0)));
    lines.into_iter().map(|(_, v)| v).collect()
}

fn errors_of(v: &Value) -> &[Value] {
    v["errors"].as_array().map_or(&[], Vec::as_slice)
}

pub fn count_lines(log_text: &str) -> u64 {
    log_text.lines().filter(|l| !l.trim().is_empty()).count() as u64
}

pub fn score(log_text: &str) -> Metrics {
    let lines = parsed(log_text);
    let mut m = Metrics {
        tool_calls: lines.len() as u64,
        ..Metrics::default()
    };
    let mut clients = BTreeSet::new();
    for (i, v) in lines.iter().enumerate() {
        let errs = errors_of(v);
        if !errs.is_empty() {
            m.error_calls += 1;
            m.reply_bytes += v["errors"].to_string().len() as u64;
            for e in errs {
                let code = e
                    .as_str()
                    .map(str::to_string)
                    .or_else(|| e["code"].as_str().map(str::to_string))
                    .unwrap_or_else(|| e.to_string());
                *m.error_codes.entry(code).or_default() += 1;
            }
        }
        let result = &v["result"];
        m.reply_bytes += match result.as_object() {
            Some(o) if o.len() == 1 && o.contains_key("truncated") => {
                o["truncated"].as_u64().unwrap_or(0)
            }
            _ => result.to_string().len() as u64,
        };
        let c = &v["client"];
        clients.insert(match (c["name"].as_str(), c["version"].as_str()) {
            (Some(n), Some(ver)) => format!("{n} {ver}"),
            (Some(n), None) => n.to_string(),
            _ => "null".to_string(),
        });
        if let Some(next) = lines.get(i + 1)
            && !errs.is_empty()
            && next["session"] == v["session"]
            && next["tool"] == v["tool"]
            && similar(&v["input"], &next["input"])
        {
            m.retry_loops += 1;
        }
    }
    m.errors_per_call = if m.tool_calls == 0 {
        0.0
    } else {
        m.error_calls as f64 / m.tool_calls as f64
    };
    m.clients = clients.into_iter().collect();
    m
}

pub fn similar(a: &Value, b: &Value) -> bool {
    let cut = |v: &Value| v.to_string().chars().take(2000).collect::<Vec<char>>();
    let (a, b) = (cut(a), cut(b));
    if a == b {
        return true;
    }
    let max = a.len().max(b.len());
    // 1 - dist/max >= 0.9, in exact integer arithmetic
    levenshtein(&a, &b) * 10 <= max
}

fn levenshtein(a: &[char], b: &[char]) -> usize {
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut cur = vec![0; b.len() + 1];
    for (i, ca) in a.iter().enumerate() {
        cur[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let sub = prev[j] + usize::from(ca != cb);
            cur[j + 1] = sub.min(prev[j + 1] + 1).min(cur[j] + 1);
        }
        std::mem::swap(&mut prev, &mut cur);
    }
    prev[b.len()]
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn line(seq: u64, tool: &str, input: Value, result: Value, errors: &[&str]) -> String {
        json!({"ts":0,"seq":seq,"tool":tool,"input":input,"result":result,"errors":errors,"duration_ms":1,
               "session":"s-1","client":{"name":"stub","version":"1"}})
        .to_string()
    }

    #[test]
    fn counts_calls_errors_and_codes() {
        let log = [
            line(
                1,
                "eval",
                json!({"expr":"(f 1)"}),
                Value::Null,
                &["resolve.unknown_var"],
            ),
            line(
                2,
                "define",
                json!({"source":"(def f (fn (x) x))"}),
                json!({"items":[]}),
                &[],
            ),
            line(
                3,
                "eval",
                json!({"expr":"(f 1)"}),
                json!({"value":"1"}),
                &[],
            ),
        ]
        .join("\n");
        let m = score(&log);
        assert_eq!((m.tool_calls, m.error_calls), (3, 1));
        assert!((m.errors_per_call - 1.0 / 3.0).abs() < 1e-9);
        assert_eq!(m.error_codes["resolve.unknown_var"], 1);
        assert_eq!(m.retry_loops, 0);
        assert_eq!(m.clients, vec!["stub 1"]);
    }

    #[test]
    fn retry_loop_is_same_tool_near_same_input_right_after_an_error() {
        let log = [
            line(
                1,
                "eval",
                json!({"expr":"(fo 1 2 3 4 5)"}),
                Value::Null,
                &["a.b"],
            ),
            line(
                2,
                "eval",
                json!({"expr":"(fo 1 2 3 4 6)"}),
                Value::Null,
                &["a.b"],
            ),
            line(
                3,
                "eval",
                json!({"expr":"(+ 9 9)"}),
                json!({"value":"18"}),
                &[],
            ),
        ]
        .join("\n");
        assert_eq!(score(&log).retry_loops, 1);
    }

    #[test]
    fn dissimilar_input_is_not_a_retry() {
        let log = [
            line(
                1,
                "eval",
                json!({"expr":"(fo 1 2 3 4 5)"}),
                Value::Null,
                &["a.b"],
            ),
            line(
                2,
                "eval",
                json!({"expr":"(totally different expression here)"}),
                Value::Null,
                &[],
            ),
        ]
        .join("\n");
        assert_eq!(score(&log).retry_loops, 0);
        let similar_pair = [
            line(
                1,
                "eval",
                json!({"expr":"(fo 1 2 3 4 5)"}),
                Value::Null,
                &["a.b"],
            ),
            line(
                2,
                "eval",
                json!({"expr":"(fo 1 2 3 4 6)"}),
                Value::Null,
                &[],
            ),
        ]
        .join("\n");
        assert_eq!(score(&similar_pair).retry_loops, 1);
    }

    #[test]
    fn sessions_do_not_mix() {
        let l = |session: &str, seq: u64, errs: &[&str]| {
            json!({"ts":0,"seq":seq,"tool":"eval","input":{"expr":"(fo 1 2 3 4 5)"},"result":null,
                   "errors":errs,"duration_ms":1,"session":session,"client":null})
            .to_string()
        };
        let log = [
            l("s-1", 1, &["a.b"]),
            l("s-2", 1, &[]),
            l("s-1", 2, &[]),
            l("s-2", 2, &[]),
        ]
        .join("\n");
        assert_eq!(score(&log).retry_loops, 1); // only s-1: seq 1 error -> seq 2
        let log = [
            l("s-1", 1, &["a.b"]),
            l("s-2", 1, &[]),
            l("s-2", 2, &["a.b"]),
        ]
        .join("\n");
        assert_eq!(score(&log).retry_loops, 0); // s-1's error is last in its session
    }

    #[test]
    fn similar_boundary_and_truncation() {
        let s = |x: &str| Value::String(x.to_string());
        // len 10 with quotes: one edit = 0.9 (similar), two = 0.8 (not)
        assert!(similar(&s("abcdefgh"), &s("abcdefgX")));
        assert!(!similar(&s("abcdefgh"), &s("abcdefXY")));
        // len 20: two edits = 0.9 (similar), three = 0.85 (not)
        assert!(similar(&s("abcdefghijklmnopqr"), &s("abcdefghijklmnoXYr")));
        assert!(!similar(&s("abcdefghijklmnopqr"), &s("abcdefghijklmnXYZr")));
        // single insertion
        assert!(similar(&s("abcdefghijklmnopqr"), &s("abcdefghijklmnopqrs")));
        // truncated to 2000 chars (multi-byte): differences past it are ignored
        let long = "é".repeat(2100);
        let other = format!("{}{}", "é".repeat(1998), "x".repeat(102));
        assert!(similar(&s(&long), &s(&other)));
    }

    #[test]
    fn reply_bytes_sums_result_and_errors() {
        let log = line(1, "eval", json!({}), json!({"value":"1"}), &["a.b"]);
        let want = json!({"value":"1"}).to_string().len() + json!(["a.b"]).to_string().len();
        assert_eq!(score(&log).reply_bytes, want as u64);
    }

    #[test]
    fn clients_are_distinct_and_sorted_and_empty_log_is_zero() {
        let l = |seq: u64, name: &str| {
            json!({"seq":seq,"tool":"eval","input":{},"result":null,"errors":[],
                   "session":"s","client":{"name":name,"version":"2"}})
            .to_string()
        };
        let log = [l(1, "zed"), l(2, "abe"), l(3, "zed")].join("\n");
        assert_eq!(score(&log).clients, vec!["abe 2", "zed 2"]);
        let m = score("");
        assert_eq!((m.tool_calls, m.errors_per_call), (0, 0.0));
    }

    #[test]
    fn lines_are_ordered_by_seq_not_file_order() {
        let log = [
            line(
                2,
                "eval",
                json!({"expr":"(fo 1 2 3 4 6)"}),
                json!({"value":"1"}),
                &[],
            ),
            line(
                1,
                "eval",
                json!({"expr":"(fo 1 2 3 4 5)"}),
                Value::Null,
                &["a.b"],
            ),
        ]
        .join("\n");
        assert_eq!(score(&log).retry_loops, 1);
    }

    #[test]
    fn truncated_result_counts_its_length() {
        let log = line(1, "eval", json!({}), json!({"truncated": 70000}), &[]);
        assert_eq!(score(&log).reply_bytes, 70000);
    }

    #[test]
    fn garbage_and_blank_lines_are_ignored() {
        let log = format!(
            "\nnot json\n{}\n   \n{{\"half\":\n",
            line(1, "eval", json!({}), json!({"value":"1"}), &[])
        );
        assert_eq!(score(&log).tool_calls, 1);
        assert_eq!(count_lines(&log), 3);
    }

    #[test]
    fn null_client_is_reported_as_null() {
        let log = json!({"ts":0,"seq":1,"tool":"eval","input":{},"result":null,"errors":[],
                         "duration_ms":1,"session":null,"client":null})
        .to_string();
        assert_eq!(score(&log).clients, vec!["null"]);
    }
}
