//! Effect handlers in the interpreter (V7 H28–H31): handle, perform, one-shot resumption,
//! unwind-drop, and how continuations meet tasks, mutexes and scopes.
#![allow(clippy::result_large_err)]

use std::time::Duration;

use alang_interp::*;
use alang_store::Codebase;

const ASK: &str = "(effect Ask (ask : (-> Int)))\n";
const STATE: &str = "(effect (State s) (get : (-> s)) (put : (-> s Unit)))\n";
const STOP: &str = "(effect Stop (stop : (-> Unit)))\n\
    (def bump (fn (m) (with-mutex (fn (n) (let ((u (stop))) (Pair (+ n 1) unit))) m)))\n";

fn cfg() -> Config {
    Config {
        timeout: Duration::from_secs(300),
        max_steps: 500_000_000,
        check_leaks: true,
        no_reuse: true,
        ..Config::default()
    }
}

/// A continuation in data (a row parameter): `Kk` resumes, `Done` is a finished body.
const KK: &str = "(data (Kk e) (Kk (-> Int (! e (Kk e)))) (Done Int))\n";
/// A suspended body that holds an open scope with a long-sleeping task.
const HELD: &str = "(def held (fn () (handle (scope (fn (s) (let ((t (spawn (fn () (sleep 1000)) s))) (ask)))) \
    (ask (k) (Kk k)) (return (x) (Done x)))))\n";

fn run(defs: &str, expr: &str) -> Result<String, alang_syntax::Diagnostic> {
    run_with(defs, expr, &cfg())
}

fn run_with(defs: &str, expr: &str, cfg: &Config) -> Result<String, alang_syntax::Diagnostic> {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(defs).unwrap_or_else(|d| panic!("{d:#?}"));
    match eval(&cb, expr, cfg) {
        Ok(e) => match e.outcome {
            EvalOutcome::Value(v) => Ok(format!("{}{v}", e.stdout)),
            o => panic!("{o:?}"),
        },
        Err(mut ds) => Err(ds.remove(0)),
    }
}

#[test]
fn a_clause_resumes_with_a_value() {
    assert_eq!(
        run(ASK, "(handle (+ (ask) (ask)) (ask (k) (k 21)))").unwrap(),
        "42"
    );
}

#[test]
fn handlers_are_deep_and_state_threads_through_resumptions() {
    let src = format!(
        "{STATE}(def incr (fn () (put (+ (get) 1))))\n\
        (def run-state (fn (s0 f) ((handle (f) (get (k) (fn (s) ((k s) s))) (put (v k) (fn (s) ((k unit) v))) (return (x) (fn (s) x))) s0)))"
    );
    assert_eq!(
        run(
            &src,
            "(run-state 5 (fn () (let ((u (incr)) (w (incr))) (get))))"
        )
        .unwrap(),
        "7"
    );
}

#[test]
fn a_clause_that_does_not_resume_drops_the_body() {
    assert_eq!(run(ASK, "(handle (+ (ask) 1) (ask (k) 0))").unwrap(), "0");
}

#[test]
fn unwind_drop_releases_a_held_mutex() {
    // The dropped body held m; the drop runs at with-mutex's yield point, before its lock check.
    let e = "(let ((m (mutex 0)) (a (handle (bump m) (stop (k) unit)))) (with-mutex (fn (n) (Pair n n)) m))";
    assert_eq!(
        run(STOP, e).unwrap(),
        "0",
        "the contents are unchanged (R6)"
    );
    let e = "(let ((m (mutex 0)) (a (handle (bump m) (stop (k) (k unit))))) (with-mutex (fn (n) (Pair n n)) m))";
    assert_eq!(run(STOP, e).unwrap(), "1");
}

#[test]
fn a_second_resume_faults_with_a_location() {
    let d = run(ASK, "(handle (ask) (ask (k) (+ (k 1) (k 2))))").unwrap_err();
    assert_eq!(d.code, "eval.resumed_twice");
    assert_eq!(d.path.as_deref(), Some("expr/clause[0]/clause-body/arg[1]"));
    assert!(d.hint.unwrap().starts_with("backtrace:\n  in expr: (k 2)"));
}

#[test]
fn resuming_a_running_continuation_faults() {
    let e = "(handle (let ((r (ref (fn (x) x)))) (handle (let ((u (ask))) ((ref-get r) 0)) \
             (ask (k) (let ((u (ref-set! k r))) (k 1))))) (ask (k) (k 0)))";
    assert_eq!(run(ASK, e).unwrap_err().code, "eval.resumed_twice");
}

#[test]
fn faults_pass_through_handlers_and_leak_nothing() {
    assert_eq!(
        run(ASK, "(handle (/ 1 0) (ask (k) (k 1)))")
            .unwrap_err()
            .code,
        "eval.div_by_zero"
    );
    assert_eq!(
        run(ASK, "(handle (+ (ask) 1) (ask (k) (panic \"clause\")))")
            .unwrap_err()
            .code,
        "eval.panic"
    );
}

#[test]
fn a_clause_may_not_yield_while_a_suspended_body_holds_a_mutex() {
    let e = "(let ((m (mutex 0))) (handle (bump m) (stop (k) (let ((u (sleep 1))) (k unit)))))";
    assert_eq!(run(STOP, e).unwrap_err().code, "mutex.yield_while_locked");
}

#[test]
fn a_continuation_is_not_sendable() {
    let e = "(handle (ask) (ask (k) (scope (fn (s) (await (spawn (fn () (k 1)) s))))))";
    assert_eq!(run(ASK, e).unwrap_err().code, "task.not_sendable");
    let e = "(handle (ask) (ask (k) (let ((c (chan 1)) (u (send k c))) 0)))";
    assert_eq!(run(ASK, e).unwrap_err().code, "task.not_sendable");
}

#[test]
fn cancelling_a_task_unwinds_its_suspended_continuation() {
    let src = format!(
        "{ASK}(def worker (fn (c) (handle (+ (ask) 1) (ask (k) (match (recv c) ((None) 0) ((Some v) (k v)))))))"
    );
    let e = "(let ((c (the (Chan Int) (chan 0))) \
              (u (scope (fn (s) (let ((t (spawn (fn () (worker c)) s)) (y (sleep 20)) (v (cancel t))) unit))))) 7)";
    assert_eq!(run(&src, e).unwrap(), "7"); // check_leaks: the dropped continuation released everything
}

#[test]
fn a_million_tail_resumptive_performs_run_in_constant_stack() {
    // In a spawned task, under one handler; a growing stack would overflow max_depth (C2).
    let src =
        format!("{ASK}(def spin (fn (n acc) (if (<= n 0) acc (spin (- n 1) (+ acc (ask))))))");
    let e = "(scope (fn (s) (await (spawn (fn () (handle (spin 1000000 0) (ask (k) (k 1)))) s))))";
    let shallow = Config {
        max_depth: 1000,
        ..cfg()
    };
    assert_eq!(run_with(&src, e, &shallow).unwrap(), "1000000");
}

#[test]
fn a_tail_resume_twice_is_blamed_on_the_resuming_frame() {
    let d = run(ASK, "(handle (ask) (ask (k) (let ((a (k 1))) (k 2))))").unwrap_err();
    assert_eq!(d.code, "eval.resumed_twice");
    assert_eq!(
        d.path.as_deref(),
        Some("expr/clause[0]/clause-body/let-body")
    );
}

#[test]
fn a_drop_that_would_park_under_a_held_mutex_faults() {
    // r's continuation holds an open scope; its last reference goes inside a with-mutex
    // callback (the callback's closure would keep a captured one alive until the callback
    // returns), and the drop runs at the next drop point, the inner `handle`: draining that
    // scope would park (C3).
    let src = format!("{ASK}{KK}{HELD}");
    let e = "(let ((m (mutex 0)) (r (ref (held)))) (with-mutex (fn (n) \
             (let ((u (ref-set! (Done 0) r))) (Pair n (handle 1 (ask (k) (k 1)))))) m))";
    assert_eq!(run(&src, e).unwrap_err().code, "mutex.yield_while_locked");
}

#[test]
fn a_drop_queued_at_a_tasks_end_runs_in_that_task() {
    // The task's result holds a continuation (not sendable, so it is released in Ret::Task)
    // whose body holds a mutex: its drop must unwind in the task (lock_depth), not in main (I1).
    let src = format!("{ASK}{KK}");
    let e = "(scope (fn (s) (let ((m (mutex 0))) (await (spawn (fn () (handle (with-mutex (fn (n) (let ((u (ask))) (Pair n (Done n)))) \
             m) (ask (k) (Kk k)))) s)))))";
    assert_eq!(run(&src, e).unwrap_err().code, "task.not_sendable");
}

#[test]
fn a_continuation_resumed_by_another_task_faults() {
    // g's initializer runs in a spawned task, which faults reading it (C3 A7). Main waits for
    // that initializer, so it reads g with no yield point between, before the task's fault
    // cancels it (a `sleep` would see the cancellation and fault with the task's fault).
    let src = format!(
        "{ASK}{KK}(def g (let ((u (sleep 5))) \
         (handle (+ (ask) 1) (ask (k) (Kk k)) (return (x) (Done x)))))"
    );
    let e = "(scope (fn (s) (let ((t (spawn (fn () (match g ((Kk f) 0) ((Done x) x))) s)) (y (sleep 1))) \
             (match g ((Kk f) (match (f 1) ((Kk h) 0) ((Done x) x))) ((Done x) x)))))";
    let d = run(&src, e).unwrap_err();
    assert_eq!(d.code, "task.not_sendable");
    assert!(d.message.contains("belongs to the task"), "{}", d.message);
}

#[test]
fn continuations_left_at_the_end_are_released() {
    // check_leaks (cfg) is the assertion: in the result, in a global, and after an unwound fault.
    let src =
        format!("{ASK}{KK}(def g (handle (+ (ask) 1) (ask (k) (Kk k)) (return (x) (Done x))))");
    assert!(
        run(
            &src,
            "(handle (+ (ask) 1) (ask (k) (Kk k)) (return (x) (Done x)))"
        )
        .is_ok()
    );
    assert_eq!(run(&src, "(match g ((Kk f) 1) ((Done x) x))").unwrap(), "1");
    let d = run(&src, "(match g ((Kk f) (/ 1 0)) ((Done x) x))").unwrap_err();
    assert_eq!(d.code, "eval.div_by_zero"); // an unwound fault: still leak-free
}

#[test]
fn the_entry_waits_for_tasks_a_suspended_scope_holds() {
    // The result holds a continuation whose open scope has a sleeping task (Q4, Wait::Orphans).
    let src = format!("{ASK}{KK}{HELD}");
    assert_eq!(
        run(&src, "(match (held) ((Kk f) 1) ((Done x) x))").unwrap(),
        "1"
    );
    // The result itself holds it: the entry's value waits until the sleeping task ends.
    assert_eq!(run(&src, "(held)").unwrap(), "(Kk <function>)");
}

/// `stash` captures a continuation in the task that runs it and leaves it in a Ref.
const STASH: &str = "(def body (fn () (+ (ask) 1)))\n\
    (def stash (fn (r) (handle (body) (ask (k) (let ((u (ref-set! (Kk k) r))) (Done 0))) \
    (return (x) (Done x)))))\n\
    (def g (let ((w (sleep 5)) (r (ref (Done 0))) (a (stash r))) r))\n";

#[test]
fn a_continuation_whose_task_has_ended_is_abandoned_when_dropped() {
    // g's initializer runs in the spawned task, so that task owns the continuation g holds.
    // It has ended when main overwrites g's contents, dropping the last reference (H29:
    // abandoned in place).
    let src = format!("{ASK}{KK}{STASH}");
    let e = "(scope (fn (s) (let ((t (spawn (fn () (let ((x g)) 0)) s)) (y (sleep 1)) \
             (u (ref-set! (Done 1) g))) 0)))";
    // The spawned task faults reading g (C3 A7), and its scope re-raises that fault, so no
    // program on this path ends with a value. Once main got g, the drop was abandoned rather
    // than faulting `internal`, and check_leaks (an unwound fault) finds nothing left.
    let d = run(&src, e).unwrap_err();
    assert_eq!(d.code, "task.not_sendable", "{d:?}");
    assert!(d.message.contains("`g` holds a Ref"), "{}", d.message);
}

#[test]
fn an_abandoned_continuation_gives_back_its_mutex() {
    // As above, but the abandoned segment is inside a with-mutex callback on mm: main can take
    // mm afterwards, and its contents are unchanged (R6).
    let src = format!(
        "{ASK}{KK}(def mm (mutex 0))\n\
         (def bodym (fn () (with-mutex (fn (n) (let ((u (ask))) (Pair (+ n 1) unit))) mm)))\n\
         (def stash (fn (r) (handle (bodym) (ask (k) (let ((u (ref-set! (Kk k) r))) (Done 0))) \
         (return (x) (Done 0)))))\n\
         (def g (let ((w (sleep 5)) (r (ref (Done 0))) (a (stash r))) r))\n"
    );
    let e = "(scope (fn (s) (let ((t (spawn (fn () (let ((x g)) 0)) s)) (y (sleep 1)) \
             (u (ref-set! (Done 1) g))) (with-mutex (fn (n) (Pair n n)) mm))))";
    // Main takes mm after the abandon (a lock fault would show instead); then the scope
    // re-raises the spawned task's fault, as above.
    let d = run(&src, e).unwrap_err();
    assert_eq!(d.code, "task.not_sendable", "{d:?}");
    assert!(d.message.contains("`g` holds a Ref"), "{}", d.message);
}

#[test]
fn a_tail_resume_does_not_count_the_frame_it_replaces() {
    // At the resume: the entry and the clause (popped by the tail call), then the segment's
    // two frames (the thunk and body): 3 frames, not 4.
    let src = format!("{ASK}(def body (fn () (+ (ask) 1)))");
    let three = Config {
        max_depth: 3,
        ..cfg()
    };
    let e = "(handle (+ 1 (body)) (ask (k) (k 1)))";
    assert_eq!(run_with(&src, e, &three).unwrap(), "3");
    let two = Config {
        max_depth: 2,
        ..cfg()
    };
    assert_eq!(
        run_with(&src, e, &two).unwrap_err().code,
        "eval.stack_overflow"
    );
}

/// H39 review, hole8: `a`'s row ends in its argument's row; a use of `a` under a `handle`
/// must keep that row, so `main`'s `logs` is in its type and an unhandled `main` is refused
/// by the checker instead of faulting at run time.
const HOLE8: &str = "(effect Fail (fail : (-> Unit)))\n(effect Log (logs : (-> Int)))\n\
    (def a (fn (f n) (if (<= n 0) (f unit) (handle (b f (- n 1)) (fail (k) 0)))))\n\
    (def b (fn (f n) (handle (a f n) (fail (k) 0))))\n\
    (def main (fn () (b (fn (u) (logs)) 2)))\n";

#[test]
fn an_argument_performed_under_a_handle_around_a_recursive_call_is_not_dropped() {
    assert_eq!(
        run(HOLE8, "(main)").unwrap_err().code,
        "type.unhandled_effect"
    );
    assert_eq!(run(HOLE8, "(handle (main) (logs (k) (k 5)))").unwrap(), "5");
}

#[test]
fn an_update_that_makes_two_effects_twins_leaves_their_joint_user_meaning_what_it_did() {
    // H25: `u` goes to todo at its old member, which still tells `a.Ask` and `b.Ask` apart.
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(namespace a)\n(effect Ask (ask : (-> Int)))")
        .unwrap();
    cb.define("(namespace b)\n(effect (Ask p) (ask : (-> Int)))")
        .unwrap();
    cb.define("(def u (fn () (handle (handle (a.ask) (b.ask (k) (k 10))) (a.ask (k) (k 1)))))")
        .unwrap();
    let value = |cb: &Codebase| match eval(cb, "(u)", &cfg()).unwrap().outcome {
        EvalOutcome::Value(v) => v.to_string(),
        o => panic!("{o:?}"),
    };
    assert_eq!(value(&cb), "1");
    let up = cb.update("b.Ask", "(effect Ask (ask : (-> Int)))").unwrap();
    assert!(up.todo.iter().any(|t| t.name == "u"), "{:?}", up.todo);
    assert_eq!(value(&cb), "1");
}
