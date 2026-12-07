//! Evals leave the worker (spec §7.2, C5 plan A1, A2, A8, A11, B6).
//!
//! Timings are generous: other processes load the machine, so the tests assert orderings and
//! lower bounds, and an upper bound only with a wide margin.

use std::time::{Duration, Instant};

use alang_interp::{Config, Halt, eval_with};
use alang_mcp::{Answer, Options, Reply, Worker, tools};
use alang_syntax::Diagnostic;
use serde_json::{Value, json};

struct Fx {
    w: Worker,
    dir: tempfile::TempDir,
}

fn fx(slots: usize) -> Fx {
    let dir = tempfile::Builder::new()
        .prefix("alang-mcp-pool-")
        .tempdir()
        .unwrap();
    let w = Worker::open_with(
        dir.path().join("code.db"),
        Options {
            eval_slots: Some(slots),
            ..Default::default()
        },
    )
    .unwrap();
    Fx { w, dir }
}

impl Fx {
    /// A tool call routed as the server routes it: pooled work runs off the worker.
    fn call(&self, tool: &str, input: Value) -> Reply {
        let tool = tool.to_string();
        self.w
            .request_blocking(move |st| tools::route(st, &tool, input, Halt::new()))
    }

    /// `call` on another thread; join the handle for its reply and when it came.
    fn spawn(&self, tool: &str, input: Value) -> std::thread::JoinHandle<(Reply, Instant)> {
        self.spawn_with(tool, input, Halt::new())
    }

    /// `spawn`, cancelled by `halt`.
    fn spawn_with(
        &self,
        tool: &str,
        input: Value,
        halt: Halt,
    ) -> std::thread::JoinHandle<(Reply, Instant)> {
        let (w, tool) = (self.w.clone(), tool.to_string());
        std::thread::spawn(move || {
            let r = w.request_blocking(move |st| tools::route(st, &tool, input, halt));
            (r, Instant::now())
        })
    }

    /// Polls the worker until `ready` holds of `(running runs, queued runs, seq)`; panics after
    /// 30 s. Waiting on state, not a fixed sleep, keeps the tests sound on a loaded machine.
    fn until(&self, what: &str, ready: impl Fn(usize, usize, u64) -> bool) {
        let deadline = Instant::now() + Duration::from_secs(30);
        loop {
            let s = self
                .w
                .call_blocking(|st| {
                    let slots = st.pool.slots();
                    Ok(json!([slots.running(), slots.queued(), st.seq]))
                })
                .unwrap();
            let n = |i: usize| s[i].as_u64().unwrap();
            if ready(n(0) as usize, n(1) as usize, n(2)) {
                return;
            }
            assert!(
                Instant::now() < deadline,
                "timed out waiting for {what}: {s}"
            );
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    /// Waits until `n` runs hold a slot.
    fn running(&self, n: usize) {
        self.until(&format!("{n} running"), |r, _, _| r == n);
    }

    fn log(&self) -> Vec<Value> {
        std::fs::read_to_string(alang_mcp::log::path(&self.dir.path().join("code.db")))
            .unwrap_or_default()
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect()
    }
}

/// `expr` after a real `ms`-millisecond sleep.
fn slow(expr: &str, ms: u64) -> Value {
    json!({"expr": format!("(let ((u (sleep {ms}))) {expr})"), "clock": "real", "timeout_ms": 60000})
}

#[test]
fn a_slow_eval_does_not_block_a_concurrent_view() {
    let f = fx(2);
    f.call("define", json!({"source": "(def x 1)"})).unwrap();
    let start = Instant::now();
    let slow_eval = f.spawn("eval", slow("x", 4000));
    f.running(1);
    f.call("view", json!({"name": "x"})).unwrap();
    let viewed = start.elapsed();
    let (r, done) = slow_eval.join().unwrap();
    assert_eq!(r.unwrap()["value"], "1");
    assert!(
        viewed < Duration::from_millis(3000),
        "view waited {viewed:?}"
    );
    assert!(done.duration_since(start) >= Duration::from_millis(4000));
}

#[test]
fn an_eval_sees_the_codebase_as_it_was_when_it_arrived() {
    let f = fx(2);
    f.call("define", json!({"source": "(def x 1)\n(def y (+ x 1))"}))
        .unwrap();
    let old = f.spawn("eval", slow("(+ x y)", 1500));
    // It has arrived (define was seq 1): its snapshot is taken.
    f.until("the eval to arrive", |_, _, seq| seq >= 2);
    f.call("update", json!({"name": "x", "source": "(def x 10)"}))
        .unwrap();
    assert_eq!(
        f.call("eval", json!({"expr": "(+ x y)"})).unwrap()["value"],
        "21"
    );
    assert_eq!(old.join().unwrap().0.unwrap()["value"], "3");
}

#[test]
fn runs_queue_for_slots_and_queue_time_is_not_running_time() {
    let f = fx(1);
    f.call(
        "define",
        json!({"source": "(def count (fn (n) (if (< n 1) 0 (count (- n 1)))))"}),
    )
    .unwrap();
    let start = Instant::now();
    let first = f.spawn("eval", slow("1", 2500));
    f.running(1);
    // Well over 4096 steps (so the deadline is polled), and well under its 1000 ms of running
    // time; it queues for over 2 s behind `first`, and still must not time out.
    let second = f.spawn("eval", json!({"expr": "(count 20000)", "timeout_ms": 1000}));
    let (r2, t2) = second.join().unwrap();
    let (r1, _) = first.join().unwrap();
    assert_eq!(r2.unwrap()["value"], "0");
    r1.unwrap();
    assert!(t2.duration_since(start) >= Duration::from_millis(2500));
}

#[test]
fn log_lines_carry_seq_and_are_written_on_completion() {
    let f = fx(2);
    let a = f.spawn("eval", slow("1", 3000));
    f.running(1);
    f.call("eval", json!({"expr": "2"})).unwrap();
    a.join().unwrap().0.unwrap();
    let log = f.log();
    let evals: Vec<(u64, String)> = log
        .iter()
        .filter(|l| l["tool"] == "eval")
        .map(|l| {
            (
                l["seq"].as_u64().unwrap(),
                l["input"]["expr"].as_str().unwrap().to_string(),
            )
        })
        .collect();
    // Completion order: the quick eval first. Arrival order (seq): the slow one first.
    assert_eq!(evals.len(), 2);
    assert_eq!(evals[0].1, "2");
    assert!(evals[0].0 > evals[1].0, "{evals:?}");
    for l in &log {
        assert!(l["seq"].is_u64() && l["duration_ms"].is_u64(), "{l}");
    }
}

#[test]
fn dispatch_from_a_worker_job_runs_pooled_work_and_replies() {
    // Tests and the CLI call `tools::dispatch` from inside a worker job: the pooled run goes
    // to a thread of its own, and its reply comes back here.
    let f = fx(1);
    let r =
        f.w.call_blocking(|st| tools::dispatch(st, "eval", json!({"expr": "(+ 1 2)"})));
    assert_eq!(r.unwrap()["value"], "3");
}

#[test]
fn a_pooled_fault_is_located_as_an_eval_in_place_locates_it() {
    // The run faults off the worker; its diagnostic is rendered back on the worker (B6).
    let f = fx(2);
    f.call(
        "define",
        json!({"source": "(def boom (fn (x) (let ((u (println \"before\"))) (/ x 0))))\n\
                          (def outer (fn (x) (+ 1 (boom x))))"}),
    )
    .unwrap();
    let pooled = f.call("eval", json!({"expr": "(outer 1)"})).unwrap_err();
    let inline =
        f.w.call_blocking(|st| tools::dispatch(st, "eval", json!({"expr": "(outer 1)"})))
            .unwrap_err();
    let direct =
        f.w.call_blocking(|st| {
            eval_with(&st.cb, "(outer 1)", &Config::default(), &mut st.cache, None)
                .map(|_| json!(null))
        })
        .unwrap_err();
    assert_eq!(pooled, direct);
    assert_eq!(inline, direct);
    assert_eq!(pooled[0].code, "eval.div_by_zero");
    assert!(pooled[0].path.is_some(), "{pooled:#?}");
    let hint = pooled[0].hint.as_deref().unwrap();
    assert!(hint.contains("boom") && hint.contains("before"), "{hint}");
    // It is logged once, with its code, after the worker rendered it.
    let faults: Vec<Value> = f
        .log()
        .into_iter()
        .filter(|l| l["tool"] == "eval")
        .collect();
    assert_eq!(faults.len(), 2, "{faults:?}");
    assert!(
        faults
            .iter()
            .all(|l| l["errors"] == json!(["eval.div_by_zero"]))
    );
}

#[test]
fn a_halted_eval_answers_eval_cancelled_with_its_output_so_far() {
    let f = fx(1);
    let h = Halt::new();
    let (w, hh) = (f.w.clone(), h.clone());
    let t = std::thread::spawn(move || {
        w.request_blocking(move |st| {
            tools::route(
                st,
                "eval",
                json!({"expr": "(let ((u (println \"partial\"))) (sleep 60000))",
                       "clock": "real", "timeout_ms": 60000}),
                hh,
            )
        })
    });
    f.running(1);
    // A slot is held before the run's pre-run halt check: a halt landing in between would
    // cancel it before it prints. Give the run time to print and reach its sleep.
    std::thread::sleep(Duration::from_millis(200));
    h.request();
    let ds = t.join().unwrap().unwrap_err();
    assert_eq!(ds[0].code, "eval.cancelled");
    assert!(
        ds[0].hint.as_deref().unwrap_or("").contains("partial"),
        "{ds:#?}"
    );
    let line = f.log().into_iter().find(|l| l["tool"] == "eval").unwrap();
    assert_eq!(line["errors"], json!(["eval.cancelled"]));
}

#[test]
fn a_queued_eval_cancelled_before_its_turn_never_runs() {
    let f = fx(1);
    // Holds the only slot far longer than the test needs; halted once the queued eval is.
    let busy = Halt::new();
    let first = f.spawn_with("eval", slow("1", 30000), busy.clone());
    f.running(1);
    let h = Halt::new();
    let (w, hh) = (f.w.clone(), h.clone());
    let t = std::thread::spawn(move || {
        w.request_blocking(move |st| {
            tools::route(st, "eval", json!({"expr": "(println \"ran\")"}), hh)
        })
    });
    f.until("the second eval to queue", |_, q, _| q == 1);
    h.request();
    let ds = t.join().unwrap().unwrap_err();
    assert_eq!(ds[0].code, "eval.cancelled");
    assert!(ds[0].message.contains("before it started"), "{ds:#?}");
    busy.request();
    let ds = first.join().unwrap().0.unwrap_err();
    assert_eq!(ds[0].code, "eval.cancelled", "{ds:#?}");
}

/// Past `max_queued` runs waiting for a slot, a new eval, check or debug run (a start, or a step
/// or eval in a session opened earlier) is refused with `mcp.busy` rather than holding another
/// thread (and, for a check, a snapshot of the image) (review R5). The refused session lives on.
#[test]
fn a_full_queue_refuses_new_runs_with_busy() {
    let f = fx(1);
    let n = alang_mcp::pool::max_queued(1);
    // A session opened before the queue fills: its steps and evals are runs too.
    let r = f
        .call("debug_start", json!({"expr": "(+ 1 (+ 2 3))"}))
        .unwrap();
    let id = r["session"].as_u64().unwrap_or_else(|| panic!("{r}"));
    // Holds the only slot until the test releases it, so nothing drains before the halt.
    let busy = Halt::new();
    let first = f.spawn_with("eval", slow("1", 30000), busy.clone());
    f.running(1);
    let h = Halt::new();
    let queued: Vec<_> = (0..n)
        .map(|_| f.spawn_with("eval", json!({"expr": "(println \"ran\")"}), h.clone()))
        .collect();
    f.until("the queue to fill", |_, q, _| q == n);
    for (tool, input) in [
        ("eval", json!({"expr": "1"})),
        ("check", json!({})),
        ("debug_start", json!({"expr": "1"})),
        ("debug_step", json!({"session": id, "mode": "step"})),
        (
            "debug_eval",
            json!({"session": id, "frame": 0, "expr": "1"}),
        ),
        ("debug_watch", json!({"session": id, "expr": "1"})),
    ] {
        let ds = f.call(tool, input).unwrap_err();
        assert_eq!(ds[0].code, "mcp.busy", "{tool}: {ds:#?}");
        assert!(
            ds[0].hint.as_deref().is_some_and(|h| h.contains("retry")),
            "{ds:#?}"
        );
    }
    // Cheap calls are not queued, so they still answer.
    f.call("ls", json!({})).unwrap();
    // The queued runs are cancelled while still waiting; then the slot is freed.
    h.request();
    for t in queued {
        assert_eq!(t.join().unwrap().0.unwrap_err()[0].code, "eval.cancelled");
    }
    busy.request();
    let ds = first.join().unwrap().0.unwrap_err();
    assert_eq!(ds[0].code, "eval.cancelled", "{ds:#?}");
    // Once the queue drains, runs are admitted again. A run counts until its thread ends,
    // just after its reply, so allow a moment for the last ones.
    let deadline = Instant::now() + Duration::from_secs(30);
    let r = loop {
        match f.call("eval", json!({"expr": "2"})) {
            Err(ds) if ds[0].code == "mcp.busy" && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(10))
            }
            r => break r,
        }
    };
    assert_eq!(r.unwrap()["value"], "2");
    // The session was refused, not ended: it still steps and evaluates.
    let s = f
        .call("debug_step", json!({"session": id, "mode": "step"}))
        .unwrap();
    assert!(s["location"].is_object(), "{s}");
    let v = f
        .call(
            "debug_eval",
            json!({"session": id, "frame": 0, "expr": "(+ 2 2)"}),
        )
        .unwrap();
    assert_eq!(v["value"], "4", "{v}");
}

#[test]
fn mutations_ignore_a_halt() {
    let f = fx(1);
    let h = Halt::new();
    h.request();
    let r = f
        .w
        .request_blocking(move |st| tools::route(st, "define", json!({"source": "(def x 1)"}), h));
    assert!(r.is_ok(), "{r:?}");
}

// Checks run in the pool too, on a snapshot, and merge what they cached back (C5b, A6).

/// Every check's budget is `secs`: an exhaustive check of a law over `Int` enumerates for all
/// of it.
fn check_time(f: &Fx, secs: u64) {
    f.w.call_blocking(move |st| {
        st.check_time = Some(Duration::from_secs(secs));
        Ok(Value::Null)
    })
    .unwrap();
}

/// A law over `Int`: its exhaustive check never completes, so it takes its whole budget. Each
/// trial costs a fixed 20000 iterations, so however fast the build, the time runs out long
/// before the enumerator's node limit could end the check early (a bare `(eq n n)` reached it
/// in under a second at opt-level 1).
const REFL: &str = "(def refl-spin (fn (k) (if (< k 1) 0 (refl-spin (- k 1)))))\n\
    (law int-refl (fn (n) (eq (+ n (refl-spin 20000)) n)))";

fn slow_check() -> Value {
    json!({"name": "int-refl", "exhaustive": true})
}

/// The one result in a check's reply.
fn only(r: &Value) -> Value {
    let checks = r["checks"].as_array().unwrap();
    assert_eq!(checks.len(), 1, "{r}");
    checks[0].clone()
}

#[test]
fn a_slow_check_does_not_block_a_concurrent_view() {
    let f = fx(2);
    f.call("define", json!({"source": format!("(def x 1)\n{REFL}")}))
        .unwrap();
    check_time(&f, 3);
    let checking = f.spawn("check", slow_check());
    f.running(1);
    f.call("view", json!({"name": "x"})).unwrap();
    let viewed = Instant::now();
    let (r, checked) = checking.join().unwrap();
    let r = r.unwrap();
    assert!(viewed < checked, "the view waited for the check");
    let c = only(&r);
    assert_eq!(
        (&c["status"], &c["evidence"]),
        (&json!("passed"), &json!("exhaustive")),
        "{r}"
    );
    // Nothing changed while it ran.
    assert!(r.get("stale").is_none(), "{r}");
    assert!(r.get("notes").is_none(), "{r}");
    // Logged when it finished.
    let line = f.log().into_iter().find(|l| l["tool"] == "check").unwrap();
    assert_eq!(line["input"], slow_check());
    // Deepening ends at its deadline (3/4 of the 3 s budget), far short of the node limit.
    assert!(c["trials"].as_u64().unwrap() < 100_000, "{r}");
    assert!(line["duration_ms"].as_u64().unwrap() >= 1000, "{line}");
}

#[test]
fn a_check_merges_what_it_cached() {
    let f = fx(2);
    f.call("define", json!({"source": REFL})).unwrap();
    check_time(&f, 1);
    let first = only(&f.call("check", slow_check()).unwrap());
    assert_eq!(first["evidence"], "exhaustive");
    // On the image: a plain check gives the cached result, and the row is there.
    let again = only(&f.call("check", json!({"name": "int-refl"})).unwrap());
    assert_eq!(again["evidence"], "exhaustive", "{again}");
    assert_eq!(again["trials"], first["trials"]);
    assert_eq!(again["bound"], first["bound"]);
    let rows =
        f.w.call_blocking(|st| {
            let rows = st.cb.cache_rows().unwrap();
            Ok(json!(
                rows.checks
                    .iter()
                    .filter(|r| r.evidence == "exhaustive")
                    .count()
            ))
        })
        .unwrap();
    assert_eq!(rows, 1);
}

#[test]
fn a_change_during_a_check_marks_it_stale() {
    let f = fx(2);
    f.call("define", json!({"source": REFL})).unwrap();
    check_time(&f, 5);
    let checking = f.spawn("check", slow_check());
    f.running(1);
    // Its own check runs inline and writes the image's cache while the slow one runs.
    let defined = f
        .call(
            "define",
            json!({"source": "(law adds-zero (fn (n) (eq (+ n 0) n)))"}),
        )
        .unwrap();
    let added = defined["checks"]
        .as_array()
        .unwrap()
        .iter()
        .find(|c| c["property"] == "adds-zero")
        .unwrap()
        .clone();
    assert_eq!(added["status"], "passed", "{defined}");
    let r = checking.join().unwrap().0.unwrap();
    assert_eq!(r["stale"], true, "{r}");
    let slow = only(&r);
    assert_eq!(slow["status"], "passed", "{r}");
    // Both results are cached.
    let refl = only(&f.call("check", json!({"name": "int-refl"})).unwrap());
    assert_eq!(
        (&refl["status"], &refl["evidence"], &refl["trials"]),
        (&json!("passed"), &json!("exhaustive"), &slow["trials"]),
        "{refl}"
    );
    let az = only(&f.call("check", json!({"name": "adds-zero"})).unwrap());
    assert_eq!(
        (&az["status"], &az["trials"]),
        (&json!("passed"), &added["trials"]),
        "{az}"
    );
    f.call("todo", json!({})).unwrap();
}

/// A sampled re-run of `int-refl`, whatever is cached; few trials, so it passes well within
/// its budget on a loaded machine. Its reply shows a stronger pass already cached when it
/// started, so only a snapshot taken before the exhaustive merge shows its own run.
fn sampled_check() -> Value {
    json!({"name": "int-refl", "seed": 7, "trials": 10})
}

/// Checks `a` then `b` on one slot, each snapshot taken before either merges, `a` merging
/// first; returns their results. Forced, not raced: both queue behind a busy eval before any
/// check's clock starts, with a second eval between them, and slots go in arrival order, so
/// the slot `a` frees goes to that eval, and `b` runs once it is halted.
fn in_order(f: &Fx, a: Value, b: Value) -> (Value, Value) {
    let (first, second) = (Halt::new(), Halt::new());
    let busy = f.spawn_with("eval", slow("1", 30000), first.clone());
    f.running(1);
    let ta = f.spawn("check", a);
    f.until("the first check to queue", |_, q, _| q == 1);
    let next = f.spawn_with("eval", slow("1", 30000), second.clone());
    f.until("the eval to queue", |_, q, _| q == 2);
    let tb = f.spawn("check", b);
    f.until("the second check to queue", |_, q, _| q == 3);
    first.request();
    // Its reply comes after its merge.
    let ra = only(&ta.join().unwrap().0.unwrap());
    f.until("the eval to take the freed slot", |r, q, _| {
        r == 1 && q == 1
    });
    second.request();
    let rb = only(&tb.join().unwrap().0.unwrap());
    for t in [busy, next] {
        let ds = t.join().unwrap().0.unwrap_err();
        assert_eq!(ds[0].code, "eval.cancelled", "{ds:#?}");
    }
    (ra, rb)
}

/// A plain check reports the cached pass: `exhaustive`'s, with its trials.
fn assert_cached_exhaustive(f: &Fx, exhaustive: &Value) {
    assert_eq!(exhaustive["evidence"], "exhaustive", "{exhaustive}");
    let plain = only(&f.call("check", json!({"name": "int-refl"})).unwrap());
    assert_eq!(plain["evidence"], "exhaustive", "{plain}");
    assert_eq!(plain["trials"], exhaustive["trials"], "{plain}");
}

/// Concurrent checks, the sampled pass merging first: the exhaustive merge replaces it.
#[test]
fn concurrent_checks_keep_the_stronger_evidence_when_it_merges_last() {
    let f = fx(1);
    f.call("define", json!({"source": REFL})).unwrap();
    check_time(&f, 3);
    let (sampled, exhaustive) = in_order(&f, sampled_check(), slow_check());
    assert_eq!(sampled["evidence"], "sampled", "{sampled}");
    assert_cached_exhaustive(&f, &exhaustive);
}

/// Concurrent checks, the exhaustive pass merging first: the sampled merge keeps it, though
/// the sampled reply shows its own run's evidence.
#[test]
fn concurrent_checks_keep_the_stronger_evidence_when_it_merges_first() {
    let f = fx(1);
    f.call("define", json!({"source": REFL})).unwrap();
    check_time(&f, 3);
    let (exhaustive, sampled) = in_order(&f, slow_check(), sampled_check());
    assert_eq!(sampled["evidence"], "sampled", "{sampled}");
    assert_cached_exhaustive(&f, &exhaustive);
}

const SORT: &str = "(data (List a) (Nil) (Cons a (List a)))
(def insert (fn (x xs) (match xs ((Nil) (Cons x (Nil))) ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (insert x r)))))))
(def sort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (insert x (sort r))))))
(def sorted? (fn (xs) (match xs ((Nil) true) ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (<= x y) (sorted? r) false)))))))
(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))
(spec sort : (-> (List Int) (List Int)) (prop sorted (fn (xs) (sorted? (sort xs)))))";

#[test]
fn adequacy_runs_in_the_pool_and_is_cached() {
    let f = fx(2);
    f.call("define", json!({"source": SORT})).unwrap();
    // Routed as the server routes it: it must hand its work to the pool, not answer at once.
    let r = f.w.request_blocking(|st| {
        let input = json!({"name": "sort", "adequacy": true});
        match tools::route(st, "check", input, Halt::new()) {
            Answer::Later(work) => Answer::Later(work),
            Answer::Now(r) => Answer::Now(Err(vec![Diagnostic::new(
                "test",
                format!("adequacy answered on the worker: {r:?}"),
            )])),
        }
    });
    let r = r.unwrap();
    assert!(r["adequacy"]["score"]["run"].as_u64().unwrap() >= 1, "{r}");
    let rows =
        f.w.call_blocking(|st| Ok(json!(st.cb.cache_rows().unwrap().adequacy.len())))
            .unwrap();
    assert_eq!(rows, 1);
}

#[test]
fn a_queued_check_cancelled_before_its_turn_never_runs() {
    let f = fx(1);
    f.call("define", json!({"source": REFL})).unwrap();
    // Were the check to run, it would soon finish and cache an exhaustive pass.
    check_time(&f, 1);
    // Holds the only slot far longer than the test needs; halted once the check is cancelled.
    let busy = Halt::new();
    let first = f.spawn_with("eval", slow("1", 10000), busy.clone());
    f.running(1);
    let h = Halt::new();
    let t = f.spawn_with("check", slow_check(), h.clone());
    f.until("the check to queue", |_, q, _| q == 1);
    h.request();
    let ds = t.join().unwrap().0.unwrap_err();
    assert_eq!(ds[0].code, "check.cancelled");
    assert!(ds[0].message.contains("before it started"), "{ds:#?}");
    busy.request();
    let ds = first.join().unwrap().0.unwrap_err();
    assert_eq!(ds[0].code, "eval.cancelled", "{ds:#?}");
    // It never ran: nothing exhaustive was cached.
    let rows =
        f.w.call_blocking(|st| {
            let rows = st.cb.cache_rows().unwrap();
            Ok(json!(
                rows.checks.iter().any(|r| r.evidence == "exhaustive")
            ))
        })
        .unwrap();
    assert_eq!(rows, false);
}

/// Whether any cached check row has a fault from a cancellation.
fn cancelled_rows(f: &Fx) -> bool {
    f.w.call_blocking(|st| {
        let rows = st.cb.cache_rows().unwrap();
        Ok(json!(rows.checks.iter().any(|r| {
            r.fault
                .as_deref()
                .is_some_and(|f| f.starts_with("eval.cancelled"))
        })))
    })
    .unwrap()
        == json!(true)
}

#[test]
fn a_cancelled_check_reports_and_caches_what_it_finished() {
    let f = fx(1);
    // Exhaustive checking finishes `a-fast` at once and runs `b-slow` until its time runs out:
    // each of its trials counts down from 5000, so the enumeration never reaches its node limit.
    f.call(
        "define",
        json!({"source": "(def count (fn (n) (if (< n 1) 0 (count (- n 1)))))
(law a-fast (fn (b) (eq (not (not b)) b)))
(law b-slow (fn (n) (eq (+ n (count 5000)) n)))"}),
    )
    .unwrap();
    check_time(&f, 30);
    // `a-fast` finished before the halt: its complete pass is cached, so the cancelled check
    // reports it without running it. (That a halted check records what finished while it ran
    // is alang-check's `a_halt_keeps_the_properties_that_finished`.)
    let fast = only(
        &f.call("check", json!({"name": "a-fast", "exhaustive": true}))
            .unwrap(),
    );
    assert_eq!(
        (&fast["status"], &fast["complete"]),
        (&json!("passed"), &json!(true)),
        "{fast}"
    );
    let h = Halt::new();
    let t = f.spawn_with("check", json!({"exhaustive": true}), h.clone());
    f.running(1);
    let halted = Instant::now();
    h.request();
    let (r, done) = t.join().unwrap();
    let took = done.duration_since(halted);
    assert!(
        took < Duration::from_secs(15),
        "took {took:?} after the halt"
    );
    let r = r.unwrap();
    assert_eq!(r["summary"]["failed"], json!([]), "{r}");
    let checks = r["checks"].as_array().unwrap();
    let by = |n: &str| checks.iter().find(|c| c["property"] == n).unwrap().clone();
    let a = by("a-fast");
    assert_eq!(
        (&a["status"], &a["complete"], &a["trials"]),
        (&json!("passed"), &json!(true), &fast["trials"]),
        "{r}"
    );
    // `b-slow` is cut short: either no layer finished (unchecked, and the reply says it was
    // cancelled), or the layers that did are a bounded pass, merged like any other result.
    let b = by("b-slow");
    let plain = only(&f.call("check", json!({"name": "b-slow"})).unwrap());
    if b["status"] == "unchecked" {
        assert_eq!(r["cancelled"]["code"], "check.cancelled", "{r}");
        assert_ne!(plain["evidence"], "exhaustive", "{plain}");
    } else {
        assert_eq!(
            (&b["status"], &b["evidence"], &b["complete"]),
            (&json!("passed"), &json!("exhaustive"), &json!(false)),
            "{r}"
        );
        assert!(r.get("cancelled").is_none(), "{r}");
        assert_eq!(
            (&plain["evidence"], &plain["trials"], &plain["bound"]),
            (&b["evidence"], &b["trials"], &b["bound"]),
            "{plain}"
        );
    }
    assert!(!cancelled_rows(&f));
}

#[test]
fn a_cancelled_adequacy_is_not_cached() {
    let f = fx(1);
    f.call("define", json!({"source": SORT})).unwrap();
    // Long enough that the halt lands while it runs.
    check_time(&f, 30);
    let h = Halt::new();
    let t = f.spawn_with(
        "check",
        json!({"name": "sort", "adequacy": true, "trials": 100000}),
        h.clone(),
    );
    f.running(1);
    std::thread::sleep(Duration::from_millis(300));
    let halted = Instant::now();
    h.request();
    let (r, done) = t.join().unwrap();
    let took = done.duration_since(halted);
    assert!(
        took < Duration::from_secs(15),
        "took {took:?} after the halt"
    );
    match r {
        Err(ds) => assert_eq!(ds[0].code, "check.cancelled", "{ds:#?}"),
        Ok(r) => {
            assert_eq!(r["cancelled"]["code"], "check.cancelled", "{r}");
            assert!(r["adequacy"]["unrun"].as_u64().unwrap() > 0, "{r}");
        }
    }
    let rows =
        f.w.call_blocking(|st| Ok(json!(st.cb.cache_rows().unwrap().adequacy.len())))
            .unwrap();
    assert_eq!(rows, 0);
    assert!(!cancelled_rows(&f));
}
