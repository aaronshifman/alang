//! MCP `check` with `prove` (V5, spec §7): proving runs in the pool on a snapshot, like
//! any check (C5b), and the proofs it records or forgets merge back into the image.
//!
//! Solver tests begin `let Some(_) = alang_smt::test_solver() else { return };` (A21).
//! Tests that need a slow attempt prove with `alang_smt::test_slow_solver` instead, which never
//! answers: they need no real solver, and never depend on its speed.

use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use alang_check::ProveConfig;
use alang_interp::Halt;
use alang_mcp::{Options, Reply, Worker, tools};
use alang_store::ProofRecord;
use serde_json::{Value, json};

static N: AtomicUsize = AtomicUsize::new(0);

struct Fx {
    dir: PathBuf,
    w: Worker,
}

impl Drop for Fx {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn fx(slots: usize) -> Fx {
    let dir = std::env::temp_dir().join(format!(
        "alang-mcp-prove-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let w = Worker::open_with(
        dir.join("code.db"),
        Options {
            eval_slots: Some(slots),
            ..Default::default()
        },
    )
    .unwrap();
    Fx { dir, w }
}

impl Fx {
    /// A tool call routed as the server routes it: pooled work runs off the worker.
    fn call(&self, tool: &str, input: Value) -> Reply {
        let tool = tool.to_string();
        self.w
            .request_blocking(move |st| tools::route(st, &tool, input, Halt::new()))
    }

    /// `call` on another thread, cancelled by `halt`; join the handle for its reply and when
    /// it came.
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

    fn spawn(&self, tool: &str, input: Value) -> std::thread::JoinHandle<(Reply, Instant)> {
        self.spawn_with(tool, input, Halt::new())
    }

    /// Waits until `n` runs hold a slot; panics after 30 s.
    fn running(&self, n: usize) {
        let deadline = Instant::now() + Duration::from_secs(30);
        loop {
            let r = self
                .w
                .call_blocking(|st| Ok(json!(st.pool.slots().running())))
                .unwrap();
            if r == json!(n) {
                return;
            }
            assert!(
                Instant::now() < deadline,
                "timed out waiting for {n} running"
            );
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    /// Every check's budget is `secs`, and a `prove` check's settings are `prove`.
    fn budgets(&self, secs: u64, prove: Option<ProveConfig>) {
        self.w
            .call_blocking(move |st| {
                st.check_time = Some(Duration::from_secs(secs));
                st.prove = prove;
                Ok(Value::Null)
            })
            .unwrap();
    }

    /// The solver of the image's cached proof of the law `name`, if it has one.
    fn proof_row(&self, name: &str) -> Option<String> {
        let name = name.to_string();
        let solver = self
            .w
            .call_blocking(move |st| {
                let p = st
                    .cb
                    .props()
                    .unwrap()
                    .into_iter()
                    .find(|p| p.name == name)
                    .unwrap();
                let row = st.cb.proof_record(p.member, None).unwrap();
                Ok(json!(row.map(|r| r.solver)))
            })
            .unwrap();
        solver.as_str().map(String::from)
    }
}

/// The one result in a check's reply.
fn only(r: &Value) -> Value {
    let checks = r["checks"].as_array().unwrap();
    assert_eq!(checks.len(), 1, "{r}");
    checks[0].clone()
}

const EASY: &str = "(law adds-zero (fn (n) (eq (+ n 0) n)))";

/// True and easily proved, but the tests that need a slow attempt prove it with
/// [`hanging`]'s solver, which never answers (as in alang-check's halt_prove).
const SLOW: &str = "(law times-zero (fn (n) (eq (* n 0) 0)))";

/// Proving with a minute for each property (each still capped by the call's budget).
fn slow_prove() -> Option<ProveConfig> {
    Some(ProveConfig {
        time: Duration::from_secs(60),
        ..ProveConfig::default()
    })
}

/// Proving with `time` for each property, by `alang_smt::test_slow_solver`: every query
/// waits until the solver is killed (its timeout, the call's deadline, or a halt).
fn hanging(time: Duration) -> Option<ProveConfig> {
    Some(ProveConfig {
        time,
        solver: Some(alang_smt::test_slow_solver()),
        ..ProveConfig::default()
    })
}

#[test]
fn a_proved_law_is_proved_and_its_proof_merged_into_the_image() {
    let Some(_) = alang_smt::test_solver() else {
        return;
    };
    let f = fx(2);
    f.call("define", json!({"source": EASY})).unwrap();
    let r = f
        .call("check", json!({"name": "adds-zero", "prove": true}))
        .unwrap();
    let c = only(&r);
    assert_eq!(
        (&c["status"], &c["evidence"], &c["proof"]["status"]),
        (&json!("passed"), &json!("proved"), &json!("proved")),
        "{r}"
    );
    assert!(c["proof"]["solver"].as_str().is_some(), "{r}");
    assert!(c["proof"]["method"].as_str().is_some(), "{r}");
    // A fully checked proof: no assumptions, no reason.
    assert!(c["proof"].get("assumptions").is_none(), "{r}");
    assert!(c["proof"].get("reason").is_none(), "{r}");
    assert!(r.get("notes").is_none(), "{r}");
    assert!(r.get("cancelled").is_none(), "{r}");
    // Merged: the image has the proof, and a plain check and a view show it.
    assert!(f.proof_row("adds-zero").is_some());
    let plain = only(&f.call("check", json!({"name": "adds-zero"})).unwrap());
    assert_eq!(
        (&plain["evidence"], &plain["proof"]["status"]),
        (&json!("proved"), &json!("proved")),
        "{plain}"
    );
    let viewed = f.call("view", json!({"name": "adds-zero"})).unwrap();
    let v = only(&viewed);
    assert_eq!(
        (&v["evidence"], &v["proof"]["status"]),
        (&json!("proved"), &json!("proved")),
        "{viewed}"
    );
}

#[test]
fn without_prove_an_unproved_law_has_no_proof() {
    let f = fx(1);
    let d = f.call("define", json!({"source": EASY})).unwrap();
    let defined = &d["checks"][0];
    assert_eq!(defined["status"], "passed", "{d}");
    assert!(defined.get("proof").is_none(), "define does not prove: {d}");
    let c = only(&f.call("check", json!({"name": "adds-zero"})).unwrap());
    assert_eq!(c["evidence"], "sampled", "{c}");
    assert!(c.get("proof").is_none(), "{c}");
}

#[test]
fn prove_does_not_apply_to_adequacy() {
    let f = fx(1);
    f.call("define", json!({"source": EASY})).unwrap();
    let ds = f
        .call(
            "check",
            json!({"name": "adds-zero", "adequacy": true, "prove": true}),
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "mcp.bad_params", "{ds:#?}");
    assert!(ds[0].message.contains("prove"), "{ds:#?}");
}

#[test]
fn a_slow_prove_does_not_block_a_concurrent_view() {
    let f = fx(2);
    f.call("define", json!({"source": format!("(def x 1)\n{SLOW}")}))
        .unwrap();
    f.budgets(3, hanging(Duration::from_secs(60)));
    let start = Instant::now();
    let proving = f.spawn("check", json!({"name": "times-zero", "prove": true}));
    f.running(1);
    // Sampling is quick; give the attempt time to reach the solver.
    std::thread::sleep(Duration::from_millis(500));
    f.call("view", json!({"name": "x"})).unwrap();
    let viewed = Instant::now();
    let (r, proved) = proving.join().unwrap();
    let r = r.unwrap();
    assert!(viewed < proved, "the view waited for the prove");
    assert!(
        proved.duration_since(start) >= Duration::from_secs(2),
        "the prove was not slow: {r}"
    );
    let c = only(&r);
    // The call's time ran out: the sampled pass stands, unproved, and nothing is cached.
    assert_eq!(
        (&c["status"], &c["evidence"], &c["proof"]["status"]),
        (&json!("passed"), &json!("sampled"), &json!("timeout")),
        "{r}"
    );
    assert!(r.get("cancelled").is_none(), "{r}");
    assert_eq!(f.proof_row("times-zero"), None);
}

#[test]
fn a_cancelled_prove_says_so_and_caches_no_proof() {
    let f = fx(1);
    // A long budget for define's own check too, so that its sampled pass is surely cached:
    // the prove below then needs no re-run, and the halt lands in the solver.
    f.budgets(30, hanging(Duration::from_secs(60)));
    let d = f.call("define", json!({"source": SLOW})).unwrap();
    assert_eq!(d["checks"][0]["status"], "passed", "{d}");
    let h = Halt::new();
    let t = f.spawn_with(
        "check",
        json!({"name": "times-zero", "prove": true}),
        h.clone(),
    );
    f.running(1);
    std::thread::sleep(Duration::from_millis(500));
    let halted = Instant::now();
    h.request();
    let (r, done) = t.join().unwrap();
    let took = done.duration_since(halted);
    assert!(
        took < Duration::from_secs(10),
        "took {took:?} after the halt"
    );
    let r = r.unwrap();
    assert_eq!(r["cancelled"]["code"], "check.cancelled", "{r}");
    let c = only(&r);
    // Neither refuted nor proved: the cached pass stands.
    assert_eq!(
        (&c["status"], &c["proof"]["status"], &c["proof"]["reason"]),
        (&json!("passed"), &json!("timeout"), &json!("cancelled")),
        "{r}"
    );
    assert_eq!(c["counterexample"], Value::Null, "{r}");
    assert_eq!(f.proof_row("times-zero"), None);
    let plain = only(&f.call("check", json!({"name": "times-zero"})).unwrap());
    assert_eq!(plain["evidence"], "sampled", "{plain}");
    assert!(plain.get("proof").is_none(), "{plain}");
}

/// A law over `Int`: its exhaustive check never completes, so it takes its whole budget.
const REFL: &str = "(law int-refl (fn (n) (eq n n)))";

#[test]
fn a_later_merged_pass_keeps_a_concurrent_proof() {
    let Some(_) = alang_smt::test_solver() else {
        return;
    };
    let f = fx(2);
    f.call("define", json!({"source": REFL})).unwrap();
    f.budgets(6, None);
    // Its snapshot has no proof; it merges its exhaustive pass once its 6 s run out, after the
    // proof is merged.
    let slow = f.spawn("check", json!({"name": "int-refl", "exhaustive": true}));
    f.running(1);
    let proving = f.spawn("check", json!({"name": "int-refl", "prove": true}));
    let p = only(&proving.join().unwrap().0.unwrap());
    assert_eq!(p["evidence"], "proved", "{p}");
    // The proof is in the image before the exhaustive reply.
    assert!(f.proof_row("int-refl").is_some());
    let rx = slow.join().unwrap().0;
    assert_eq!(only(&rx.unwrap())["evidence"], "exhaustive");
    // The exhaustive pass's merge kept the proof: the pass shows as proved.
    let plain = only(&f.call("check", json!({"name": "int-refl"})).unwrap());
    assert_eq!(
        (&plain["evidence"], &plain["proof"]["status"]),
        (&json!("proved"), &json!("proved")),
        "{plain}"
    );
    // So does a later sampled re-run with another seed.
    let reseeded = only(
        &f.call("check", json!({"name": "int-refl", "seed": 7}))
            .unwrap(),
    );
    assert_eq!(reseeded["evidence"], "proved", "{reseeded}");
    let viewed = only(&f.call("view", json!({"name": "int-refl"})).unwrap());
    assert_eq!(viewed["evidence"], "proved", "{viewed}");
}

#[test]
fn a_proof_forgotten_on_the_snapshot_is_forgotten_in_the_image() {
    let f = fx(1);
    f.call("define", json!({"source": SLOW})).unwrap();
    // A valid proof by another solver: `prove` re-proves it with the running one (A15), the
    // solver runs out of its own 300 ms, and the row is forgotten.
    f.w.call_blocking(|st| {
        let p = st
            .cb
            .props()
            .unwrap()
            .into_iter()
            .find(|p| p.name == "times-zero")
            .unwrap();
        st.cb
            .record_proof(&ProofRecord {
                prop: p.member,
                implementation: None,
                method: "smt".into(),
                solver: "z3 0.0.1".into(),
                encoding: alang_smt::ENCODING_VERSION,
                assumptions: "[]".into(),
            })
            .unwrap();
        Ok(Value::Null)
    })
    .unwrap();
    let shown = only(&f.call("check", json!({"name": "times-zero"})).unwrap());
    assert_eq!(shown["evidence"], "proved", "{shown}");
    f.budgets(30, hanging(Duration::from_millis(300)));
    let r = f
        .call("check", json!({"name": "times-zero", "prove": true}))
        .unwrap();
    let c = only(&r);
    assert_eq!(c["proof"]["status"], "timeout", "{r}");
    assert_ne!(c["proof"]["reason"], "cancelled", "{r}");
    assert_eq!(f.proof_row("times-zero"), None, "{r}");
    let plain = only(&f.call("check", json!({"name": "times-zero"})).unwrap());
    assert_eq!(plain["evidence"], "sampled", "{plain}");
}

#[test]
fn no_solver_is_a_call_level_info_note() {
    let f = fx(1);
    f.call("define", json!({"source": EASY})).unwrap();
    f.budgets(
        30,
        Some(ProveConfig {
            solver: Some("none".into()),
            ..ProveConfig::default()
        }),
    );
    let r = f
        .call("check", json!({"name": "adds-zero", "prove": true}))
        .unwrap();
    let c = only(&r);
    assert_eq!(
        (&c["status"], &c["evidence"], &c["proof"]["status"]),
        (&json!("passed"), &json!("sampled"), &json!("no_solver")),
        "{r}"
    );
    let notes = r["notes"].as_array().expect("a notes array");
    assert_eq!(notes.len(), 1, "{r}");
    let n = &notes[0];
    assert_eq!(
        (&n["code"], &n["severity"]),
        (&json!("check.no_solver"), &json!("info")),
        "{r}"
    );
    assert_eq!(
        n["message"],
        "no SMT solver: no proof could be attempted this call (cached proofs still count)",
        "{r}"
    );
    // The why is in each result's proof.
    assert_eq!(c["proof"]["reason"], "no SMT solver: ALANG_SMT=none", "{r}");
    let hint = n["hint"].as_str().unwrap();
    for needed in ["ALANG_SMT", "mise install", "brew install z3"] {
        assert!(hint.contains(needed), "{hint}");
    }
    // Without `prove` there is no note.
    let plain = f.call("check", json!({"name": "adds-zero"})).unwrap();
    assert!(plain.get("notes").is_none(), "{plain}");
}

#[test]
fn update_never_proves() {
    let Some(_) = alang_smt::test_solver() else {
        return;
    };
    let f = fx(1);
    f.call(
        "define",
        json!({"source": "(def double (fn (n) (+ n n)))
(spec double : (-> Int Int) (prop twice (fn (n) (eq (double n) (* 2 n)))))"}),
    )
    .unwrap();
    // Proving settings are in place and a solver runs, but a mutation's checks never prove.
    f.budgets(30, slow_prove());
    let r = f
        .call(
            "update",
            json!({"name": "double", "source": "(def double (fn (n) (* n 2)))"}),
        )
        .unwrap();
    let checks = r["checks"].as_array().unwrap();
    assert!(!checks.is_empty(), "{r}");
    for c in checks {
        assert_eq!(c["status"], "passed", "{r}");
        assert!(c.get("proof").is_none(), "{r}");
    }
}

#[test]
fn unchecked_preconditions_are_a_call_level_info_note() {
    let Some(_) = alang_smt::test_solver() else {
        return;
    };
    // V6 A20: `shout` calls `pred`, whose requires row its String input keeps out of reach of
    // the solver; `safe` is checked, so only `shout` is named.
    let f = fx(1);
    f.call(
        "define",
        json!({"source": "(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))))
(def shout (fn (s n) (if (eq (string-length s) 0) (pred n) n)))
(spec shout : (-> String Int Int) (prop any (fn (s n) (eq (shout s n) (shout s n)))))
(def safe (fn (n) (if (> n 0) (pred n) 0)))
(spec safe : (-> Int Int) (prop any (fn (n) (eq (safe n) (safe n)))))"}),
    )
    .unwrap();
    f.budgets(
        120,
        Some(ProveConfig {
            time: Duration::from_secs(20),
            ..ProveConfig::default()
        }),
    );
    let r = f.call("check", json!({"prove": true})).unwrap();
    let notes = r["notes"].as_array().expect("a notes array");
    let n = notes
        .iter()
        .find(|n| n["code"] == "check.preconditions_unchecked")
        .unwrap_or_else(|| panic!("{r}"));
    assert_eq!(n["severity"], "info", "{r}");
    let m = n["message"].as_str().unwrap();
    assert!(m.contains("`shout` (uses String in shout)"), "{m}");
    assert!(!m.contains("`safe`"), "{m}");
    // Without prove there is no such note.
    let r = f.call("check", json!({"name": "shout"})).unwrap();
    assert!(
        r.get("notes").is_none_or(|ns| !ns
            .as_array()
            .unwrap()
            .iter()
            .any(|n| n["code"] == "check.preconditions_unchecked")),
        "{r}"
    );
}

/// Sequences (not `List`, which std has too) with `append` and `rev`, each with a spec: `rev/len` follows from `append/len-sum`.
const MODULAR: &str = "(data (Seq a) (Empty) (Push a (Seq a)))
(def append (fn (xs ys) (match xs ((Empty) ys) ((Push x r) (Push x (append r ys))))))
(def length (fn (xs) (match xs ((Empty) 0) ((Push _ r) (+ 1 (length r))))))
(spec append : (forall (a) (-> (Seq a) (Seq a) (Seq a)))
  (prop len-sum (fn (xs ys) (eq (length (append xs ys)) (+ (length xs) (length ys))))))
(def rev (fn (xs) (match xs ((Empty) (Empty)) ((Push x r) (append (rev r) (Push x (Empty)))))))
(spec rev : (forall (a) (-> (Seq a) (Seq a))) (prop len (fn (xs) (eq (length (rev xs)) (length xs)))))";

/// A minute per property, with the modular attempt's cap (V6 A7) raised to half of it, so a
/// loaded machine never turns the modular proof into a fallback.
fn generous() -> Option<ProveConfig> {
    Some(ProveConfig {
        time: Duration::from_secs(60),
        modular_cap: Duration::from_secs(30),
        ..ProveConfig::default()
    })
}

#[test]
fn a_modular_proof_names_its_callees() {
    let Some(_) = alang_smt::test_solver() else {
        return;
    };
    let f = fx(1);
    f.call("define", json!({"source": MODULAR})).unwrap();
    f.budgets(240, generous());
    let r = f
        .call("check", json!({"name": "append", "prove": true}))
        .unwrap();
    assert_eq!(only(&r)["proof"]["status"], "proved", "{r}");
    assert!(only(&r)["proof"].get("callees").is_none(), "{r}");
    let r = f
        .call("check", json!({"name": "rev", "prove": true}))
        .unwrap();
    let p = &only(&r)["proof"];
    assert_eq!(
        (&p["status"], &p["method"], &p["callees"], &p["by"]),
        (
            &json!("proved"),
            &json!("modular"),
            &json!(["append"]),
            &json!("induction on xs")
        ),
        "{r}"
    );
}

#[test]
fn a_precondition_warning_is_among_the_warnings() {
    let Some(_) = alang_smt::test_solver() else {
        return;
    };
    let f = fx(1);
    f.call(
        "define",
        json!({"source": "(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))))
(def back (fn (n) (pred n)))
(spec back : (-> Int Int) (prop any (fn (n) (eq (back n) (back n)))))"}),
    )
    .unwrap();
    f.budgets(
        120,
        Some(ProveConfig {
            time: Duration::from_secs(20),
            ..ProveConfig::default()
        }),
    );
    let r = f
        .call("check", json!({"name": "back", "prove": true}))
        .unwrap();
    let c = only(&r);
    assert_eq!(c["status"], "passed", "{r}");
    let w = c["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .find(|w| w["code"] == "spec.precondition")
        .unwrap_or_else(|| panic!("{r}"));
    let m = w["message"].as_str().unwrap();
    assert!(
        m.contains("`back` calls `pred`") && m.contains("pred/pos"),
        "{m}"
    );
}

/// A user `List` with std's shape: the same data member as `lib.std.list.List`, under the
/// user's names.
const TWIN: &str = "(data (List a) (Nil) (Cons a (List a)))
(def len (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (len r))))))
(law len-cons (fn (x xs) (eq (len (Cons x xs)) (+ 1 (len xs)))))
(law no-big-head (fn (xs) (match xs ((Cons x _) (not (eq x 123456789))) ((Nil) true))))";

#[test]
fn a_twin_of_a_std_type_is_proved_and_decoded_under_the_users_names() {
    let Some(_) = alang_smt::test_solver() else {
        return;
    };
    let f = fx(1);
    f.call("define", json!({"source": TWIN})).unwrap();
    f.budgets(120, slow_prove());
    // True: proved, and decoding the solver's values never trips over the twin's two names.
    let r = f
        .call("check", json!({"name": "len-cons", "prove": true}))
        .unwrap();
    assert_eq!(only(&r)["proof"]["status"], "proved", "{r}");
    // False only at 123456789, which sampling misses: the solver's counterexample is shown
    // with the user's constructors, and pasted back it falsifies the law.
    let r = f
        .call("check", json!({"name": "no-big-head", "prove": true}))
        .unwrap();
    let c = only(&r);
    assert_eq!(
        (&c["status"], &c["proof"]["status"]),
        (&json!("failed"), &json!("refuted")),
        "{r}"
    );
    let ce = c["counterexample"][0].as_str().unwrap();
    assert!(ce.starts_with("(Cons 123456789 "), "{ce}");
    assert!(!ce.contains("lib."), "{ce}");
    let e = f
        .call(
            "eval",
            json!({"expr": format!(
                "((fn (xs) (match xs ((Cons x _) (not (eq x 123456789))) ((Nil) true))) {ce})"
            )}),
        )
        .unwrap();
    assert_eq!(
        (&e["value"], &e["type"]),
        (&json!("false"), &json!("Bool")),
        "{e}"
    );
}
