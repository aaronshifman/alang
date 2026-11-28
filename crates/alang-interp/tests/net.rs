//! N4 builtins in the interpreter. Loopback only; ports come from port 0 and listener-addr.
#![allow(clippy::result_large_err)]

use std::time::Duration;

use alang_interp::{Config, EvalOutcome, eval};
use alang_store::Codebase;

fn cfg(seed: u64) -> Config {
    Config {
        seed,
        timeout: Duration::from_secs(20),
        check_leaks: true,
        no_reuse: true,
        ..Config::default()
    }
}

fn value_with(defs: &str, src: &str, seed: u64) -> String {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap_or_else(|ds| panic!("{ds:#?}"));
    }
    match eval(&c, src, &cfg(seed))
        .unwrap_or_else(|ds| panic!("{src}: {ds:#?}"))
        .outcome
    {
        EvalOutcome::Value(v) => v,
        o => panic!("{src}: {o:?}"),
    }
}

fn value(src: &str) -> String {
    value_with("", src, 0)
}

fn fault(src: &str) -> String {
    let c = Codebase::open_in_memory().unwrap();
    eval(&c, src, &cfg(0)).unwrap_err()[0].code.clone()
}

#[test]
fn literals_resolve_to_themselves_and_bad_hosts_are_not_found() {
    assert_eq!(
        value("(net-resolve \"127.0.0.1\")"),
        "(Ok (array \"127.0.0.1\"))"
    );
    assert_eq!(value("(net-resolve \"::1\")"), "(Ok (array \"::1\"))");
    for h in ["", "no such host", "a\\tb"] {
        assert_eq!(
            value(&format!("(net-resolve \"{h}\")")),
            "(Err (HostNotFound))",
            "{h:?}"
        );
    }
    let long = "a".repeat(254);
    assert_eq!(
        value(&format!("(net-resolve \"{long}\")")),
        "(Err (HostNotFound))"
    );
}

#[test]
fn listen_on_port_zero_reports_the_chosen_port() {
    let v = value(
        "(match (tcp-listen \"127.0.0.1\" 0) ((Ok l) (match (listener-addr l) ((Pair h p) (Pair h (> p 0))))) ((Err e) (Pair (show e) false)))",
    );
    assert_eq!(v, "(Pair \"127.0.0.1\" true)");
}

#[test]
fn listening_twice_on_one_port_is_addr_in_use() {
    let v = value(
        // `l` is used after the second listen: a listener closes when its last reference drops.
        "(match (tcp-listen \"127.0.0.1\" 0) ((Ok l) (match (listener-addr l) ((Pair h p) (let ((r (match (tcp-listen h p) ((Ok m) \"bound twice\") ((Err e) (show e)))) (u (listener-close l))) r)))) ((Err e) (show e)))",
    );
    assert_eq!(v, "\"(AddrInUse)\"");
}

// net.bad_size is tested in Task 2 (it needs a Conn).
#[test]
fn bad_ports_and_sizes_fault() {
    assert_eq!(fault("(tcp-listen \"127.0.0.1\" 65536)"), "net.bad_port");
    assert_eq!(fault("(tcp-connect \"127.0.0.1\" -1)"), "net.bad_port");
}

// Closed after close is tested in Task 2 (it needs tcp-accept).
#[test]
fn a_closed_listener_says_closed_and_close_is_idempotent() {
    let v = value(
        "(match (tcp-listen \"127.0.0.1\" 0) ((Ok l) (let ((a (listener-close l)) (b (listener-close l))) (match (listener-addr l) ((Pair h p) (> p 0))))) ((Err e) false))",
    );
    assert_eq!(v, "true");
}

#[test]
fn eval_shows_a_listener_by_its_address() {
    let v = value("(tcp-listen \"127.0.0.1\" 0)");
    assert!(
        v.starts_with("(Ok <listener 127.0.0.1:") && v.ends_with(">)"),
        "{v}"
    );
}

#[test]
fn show_refuses_sockets() {
    let c = Codebase::open_in_memory().unwrap();
    let ds = eval(
        &c,
        "(match (tcp-listen \"127.0.0.1\" 0) ((Ok l) (show l)) ((Err e) \"\"))",
        &cfg(0),
    )
    .unwrap_err();
    assert!(ds[0].code.starts_with("type."), "{ds:#?}");
}

#[test]
fn eval_shows_an_ipv6_listener_bracketed() {
    if std::net::TcpListener::bind("[::1]:0").is_err() {
        eprintln!("skipped: no IPv6 loopback");
        return;
    }
    let v = value("(tcp-listen \"::1\" 0)");
    assert!(
        v.starts_with("(Ok <listener [::1]:") && v.ends_with(">)"),
        "{v}"
    );
}

#[test]
fn a_bad_host_is_not_found_even_at_the_socket_limit() {
    let c = Codebase::open_in_memory().unwrap();
    let cfg = Config {
        max_sockets: 0,
        ..cfg(0)
    };
    let v = match eval(&c, "(tcp-listen \"no such host\" 0)", &cfg)
        .unwrap()
        .outcome
    {
        EvalOutcome::Value(v) => v,
        o => panic!("{o:?}"),
    };
    assert_eq!(v, "(Err (HostNotFound))");
    let ds = eval(&c, "(tcp-listen \"127.0.0.1\" 0)", &cfg).unwrap_err();
    assert_eq!(ds[0].code, "eval.too_many_sockets", "{ds:#?}");
}

// ---- Task 2: the parking operations ----

/// An echo server on port 0 that serves one connection, and helpers.
const ECHO: &str = "\
(def port-of (fn (l) (match (listener-addr l) ((Pair h p) p))))\n\
(def echo-one (fn (l) (match (tcp-accept l) ((Err e) unit) ((Ok c) (echo-loop c)))))\n\
(def echo-loop (fn (c) (match (tcp-read c 4096) ((Err e) unit) ((Ok b) (if (eq (bytes-length b) 0) (let ((x (tcp-shutdown c))) unit) (match (tcp-write c b) ((Ok u) (echo-loop c)) ((Err e) unit)))))))\n\
(def read-all (fn (c acc) (match (tcp-read c 4096) ((Err e) (Err e)) ((Ok b) (if (eq (bytes-length b) 0) (Ok acc) (read-all c (bytes-append acc b)))))))\n\
(def ok (fn (r) (match r ((Ok x) x) ((Err e) (panic (show e))))))\n\
(def count-all (fn (c n) (match (tcp-read c 65536) ((Err e) (Err e)) ((Ok b) (if (eq (bytes-length b) 0) (Ok n) (count-all c (+ n (bytes-length b))))))))\n\
(def dbl (fn (b n) (if (eq n 0) b (dbl (bytes-append b b) (- n 1)))))\n\
(def count-last (fn (c n x) (match (tcp-read c 65536) ((Err e) (Err e)) ((Ok b) (let ((k (bytes-length b))) (if (eq k 0) (Ok (Pair n x)) (count-last c (+ n k) (bytes-get b (- k 1)))))))))\n";

/// Binds `l` to a listener, `c` to a client conn and `sc` to the server side of it.
const PAIR: &str = "(l (ok (tcp-listen \"127.0.0.1\" 0))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (sc (ok (tcp-accept l)))";

fn seeds(src: &str, want: &str) {
    for seed in 0..5 {
        assert_eq!(value_with(ECHO, src, seed), want, "seed {seed}: {src}");
    }
}

fn fault_with(defs: &str, src: &str, cfg: &Config) -> String {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(defs).unwrap_or_else(|ds| panic!("{ds:#?}"));
    match eval(&c, src, cfg) {
        Err(ds) => ds[0].code.clone(),
        Ok(e) => panic!("{src}: {:?}", e.outcome),
    }
}

#[test]
fn echo_with_half_close() {
    seeds(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (t (spawn s (fn () (echo-one l)))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (w (ok (tcp-write c #x\"68656c6c6f\"))) (h (ok (tcp-shutdown c)))) (read-all c #x\"\"))))",
        "(Ok #x\"68656c6c6f\")",
    );
}

#[test]
fn a_large_write_parks_and_keeps_its_progress() {
    // 2 MiB is more than a loopback socket buffers, so the write parks part-way.
    seeds(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (t (spawn s (fn () (count-all (ok (tcp-accept l)) 0)))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (w (ok (tcp-write c (dbl #x\"61\" 21)))) (h (ok (tcp-shutdown c)))) (await t))))",
        "(Ok 2097152)",
    );
}

#[test]
fn cancelling_a_parked_write_leaves_the_conn_usable() {
    // The server doesn't read until main says so, after the timeout, so the 32 MiB write
    // fills the buffers and parks, and the timeout cancels it. The next write must start from
    // its own first byte (`write_off` was cleared): the last byte the server sees is its 0x02.
    seeds(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (go (chan 1)) (t (spawn s (fn () (let ((sc (ok (tcp-accept l))) (g (recv go))) (count-last sc 0 0))))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (big (dbl #x\"61\" 25)) (r (timeout 200 (fn () (tcp-write c big)))) (q (send go unit)) (w (tcp-write c #x\"02\")) (h (tcp-shutdown c)) (n (await t))) (Pair r (Pair w (match n ((Ok (Pair k x)) (Pair (> k 1) x)) ((Err e) (Pair false 0))))))))",
        "(Pair (None) (Pair (Ok unit) (Pair true 2)))",
    );
}

#[test]
fn closing_under_a_parked_write_says_closed_and_drops_its_progress() {
    // The main task parks writing 32 MiB to a peer that doesn't read; another task closes the
    // conn. The next write, on a fresh conn, must send its own byte from the start.
    seeds(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (srv (spawn s (fn () (let ((s1 (ok (tcp-accept l))) (s2 (ok (tcp-accept l))) (r (read-all s2 #x\"\")) (z (tcp-close s1))) r)))) (c1 (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (big (dbl #x\"61\" 25)) (b (spawn s (fn () (let ((u (sleep 50))) (tcp-close c1))))) (r (tcp-write c1 big)) (c2 (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (w (tcp-write c2 #x\"02\")) (h (tcp-shutdown c2)) (got (await srv))) (Pair r (Pair w got)))))",
        "(Pair (Err (Closed)) (Pair (Ok unit) (Ok #x\"02\")))",
    );
}

#[test]
fn shutting_down_a_closed_conn_says_closed() {
    assert_eq!(
        value_with(
            ECHO,
            &format!("(let ({PAIR} (x (tcp-close c)) (r (tcp-shutdown c)) (y (tcp-close sc))) r)"),
            0
        ),
        "(Err (Closed))"
    );
}

#[test]
fn connecting_by_name_reaches_a_loopback_listener() {
    use std::net::ToSocketAddrs;
    let v4 = std::net::IpAddr::from([127, 0, 0, 1]);
    let resolves = ("localhost", 0u16)
        .to_socket_addrs()
        .is_ok_and(|mut a| a.any(|a| a.ip() == v4));
    if !resolves {
        eprintln!("skipped: localhost doesn't resolve to 127.0.0.1");
        return;
    }
    // The listener is on 127.0.0.1 only; if localhost resolves to ::1 first, that address is
    // refused and the connect goes on to the next.
    assert_eq!(
        value_with(
            ECHO,
            "(let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (c (tcp-connect \"localhost\" (port-of l))) (sc (ok (tcp-accept l)))) (match c ((Ok x) (match (conn-addrs x) ((Pair a (Pair h p)) (Pair h (eq p (port-of l)))))) ((Err e) (Pair (show e) false))))",
            0
        ),
        "(Pair \"127.0.0.1\" true)"
    );
}

#[test]
fn a_peer_close_reads_as_eof() {
    seeds(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (t (spawn s (fn () (match (tcp-accept l) ((Ok c) (tcp-close c)) ((Err e) unit))))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l))))) (tcp-read c 10))))",
        "(Ok #x\"\")",
    );
}

#[test]
fn connecting_to_a_port_nothing_listens_on_is_refused() {
    // A port held by a connected socket, which nobody listens on, refuses (macOS lets a SYN
    // to a bound, non-listening socket time out). Holding the connection keeps the port taken.
    let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let held = std::net::TcpStream::connect(l.local_addr().unwrap()).unwrap();
    let port = held.local_addr().unwrap().port();
    assert_eq!(
        value(&format!("(tcp-connect \"127.0.0.1\" {port})")),
        "(Err (Refused))"
    );
    drop((held, l));
}

#[test]
fn connecting_to_no_such_host_is_host_not_found() {
    assert_eq!(
        value("(tcp-connect \"no such host\" 80)"),
        "(Err (HostNotFound))"
    );
}

#[test]
fn a_second_reader_is_busy_but_a_writer_is_not() {
    seeds(
        &format!(
            "(scope (fn (s) (let ({PAIR} (a (spawn s (fn () (tcp-read sc 10)))) (u (sleep 50)) (b (tcp-read sc 10)) (w (tcp-write sc #x\"02\")) (x (ok (tcp-write c #x\"01\")))) (Pair b (Pair w (await a))))))"
        ),
        "(Pair (Err (Busy)) (Pair (Ok unit) (Ok #x\"01\")))",
    );
}

#[test]
fn a_second_accepter_is_busy() {
    seeds(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (a (spawn s (fn () (match (tcp-accept l) ((Ok c) true) ((Err e) false))))) (u (sleep 50)) (b (match (tcp-accept l) ((Ok c) \"accepted\") ((Err e) (show e)))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l))))) (Pair b (await a)))))",
        "(Pair \"(Busy)\" true)",
    );
}

#[test]
fn closing_under_a_parked_read_says_closed() {
    seeds(
        &format!(
            "(scope (fn (s) (let ({PAIR} (a (spawn s (fn () (tcp-read sc 10)))) (u (sleep 50)) (x (tcp-close sc)) (r (await a)) (w (tcp-write sc #x\"01\")) (v (tcp-close c))) (Pair r w))))"
        ),
        "(Pair (Err (Closed)) (Err (Closed)))",
    );
}

#[test]
fn closing_under_a_parked_accept_says_closed() {
    seeds(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (a (spawn s (fn () (match (tcp-accept l) ((Ok c) \"accepted\") ((Err e) (show e)))))) (u (sleep 50)) (x (listener-close l)) (r (await a)) (b (match (tcp-accept l) ((Ok c) \"accepted\") ((Err e) (show e))))) (Pair r b))))",
        "(Pair \"(Closed)\" \"(Closed)\")",
    );
}

#[test]
fn cancelling_a_parked_read_leaves_the_conn_usable() {
    seeds(
        &format!(
            "(let ({PAIR} (r (timeout 100 (fn () (tcp-read sc 10)))) (w (ok (tcp-write c #x\"01\")))) (Pair r (tcp-read sc 10)))"
        ),
        "(Pair (None) (Ok #x\"01\"))",
    );
}

#[test]
fn cancelling_a_parked_accept_leaves_the_listener_usable() {
    seeds(
        "(let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (r (timeout 100 (fn () (match (tcp-accept l) ((Ok c) true) ((Err e) false))))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (a (match (tcp-accept l) ((Ok x) true) ((Err e) false))) (v (tcp-close c))) (Pair r a))",
        "(Pair (None) true)",
    );
}

/// Helpers for the one-writer tests. `slow-check c exp n` reads `c` to EOF, 64 KiB at a time with
/// a 1 ms sleep after each read, so a big write to it parks and is woken many times. Each read
/// must be the next slice of `exp`: the count read, or -1 at the first byte out of place.
/// `retry-write c b k` writes `b` until it isn't Busy: `(Pair busies "ok")`, or `(Pair busies e)`
/// at another error. Between tries it sleeps 0 ms, a yield, so it is runnable whenever the poll
/// wakes a parked writer. With 1 ms sleeps the interpreter would resume it only just after a poll
/// (they are at most once per ms while a task can run), when the writer is parked again.
const WRITERS: &str = "\
(def slow-check (fn (c exp n) (match (tcp-read c 65536) ((Err e) -2) ((Ok b) (let ((k (bytes-length b))) (if (eq k 0) n (if (> (+ n k) (bytes-length exp)) -1 (if (eq b (bytes-slice exp n (+ n k))) (let ((u (sleep 1))) (slow-check c exp (+ n k))) -1))))))))\n\
(def retry-write (fn (c b k) (match (tcp-write c b) ((Ok u) (Pair k \"ok\")) ((Err (Busy)) (let ((u (sleep 0))) (retry-write c b (+ k 1)))) ((Err e) (Pair k (show e))))))\n";

/// A writes 32 MiB of 0x61 to a peer that drains it slowly, so A parks and is woken many times.
/// B starts once A is parked and retries 16 bytes of 0x62 until it isn't Busy. A write holds the
/// slot from its start until it returns, woken or not, so B's first success comes after A's
/// last byte: the peer reads exactly A's bytes, then B's.
const ONE_WRITER: &str = "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (big (dbl #x\"61\" 25)) (bm (bytes-from-array (array-new 16 98))) (exp (bytes-append big bm)) (t (spawn s (fn () (let ((sc (ok (tcp-accept l)))) (slow-check sc exp 0))))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (b (spawn s (fn () (let ((u (sleep 50))) (retry-write c bm 0))))) (a (tcp-write c big)) (r (await b)) (h (tcp-shutdown c)) (n (await t))) (Pair a (Pair (match r ((Pair k x) (Pair (> k 0) x))) (eq n (bytes-length exp)))))))";
const ONE_WRITER_WANT: &str = "(Pair (Ok unit) (Pair (Pair true \"ok\") true))";

/// A's 32 MiB write parks (nobody reads yet) and B is Busy; A's timeout cancels it, which frees
/// the slot, and B's next write goes through and arrives last.
const CANCEL_FREES_THE_WRITER: &str = "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (go (chan 1)) (big (dbl #x\"61\" 25)) (t (spawn s (fn () (let ((sc (ok (tcp-accept l))) (g (recv go))) (count-last sc 0 0))))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (a (spawn s (fn () (timeout 200 (fn () (tcp-write c big)))))) (u (sleep 50)) (b1 (tcp-write c #x\"02\")) (ra (await a)) (q (send go unit)) (b2 (tcp-write c #x\"02\")) (h (tcp-shutdown c)) (n (await t))) (Pair b1 (Pair ra (Pair b2 (match n ((Ok (Pair k x)) (Pair (> k 1) x)) ((Err e) (Pair false 0)))))))))";
const CANCEL_FREES_THE_WRITER_WANT: &str =
    "(Pair (Err (Busy)) (Pair (None) (Pair (Ok unit) (Pair true 2))))";

#[test]
fn a_write_holds_its_slot_until_it_returns() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&format!("{ECHO}{WRITERS}"))
        .unwrap_or_else(|ds| panic!("{ds:#?}"));
    for seed in 0..5 {
        // B's tries are bounded by time (A's write, about 0.5 s), not by steps.
        let cfg = Config {
            max_steps: 1_000_000_000,
            ..cfg(seed)
        };
        let r = eval(&c, ONE_WRITER, &cfg).unwrap_or_else(|ds| panic!("seed {seed}: {ds:#?}"));
        assert_eq!(
            r.outcome,
            EvalOutcome::Value(ONE_WRITER_WANT.into()),
            "seed {seed}"
        );
    }
}

#[test]
fn cancelling_a_write_frees_its_slot() {
    let defs = format!("{ECHO}{WRITERS}");
    for seed in 0..5 {
        assert_eq!(
            value_with(&defs, CANCEL_FREES_THE_WRITER, seed),
            CANCEL_FREES_THE_WRITER_WANT,
            "seed {seed}"
        );
    }
}

/// `tcp-shutdown` takes no slot. Under a parked write it shuts the write side, which wakes the
/// writer (the poll sees the descriptor writable); its next send fails, so the write ends in
/// `(Reset)`, well before its timeout, with the rest unsent.
#[test]
fn shutting_down_under_a_parked_write_resets_it() {
    seeds(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (go (chan 1)) (big (dbl #x\"61\" 25)) (t (spawn s (fn () (let ((sc (ok (tcp-accept l))) (g (recv go))) (count-last sc 0 0))))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (a (spawn s (fn () (timeout 3000 (fn () (tcp-write c big)))))) (u (sleep 50)) (h (tcp-shutdown c)) (q (send go unit)) (ra (await a)) (n (await t))) (Pair h (Pair ra (match n ((Ok (Pair k x)) (> k 0)) ((Err e) false)))))))",
        "(Pair (Ok unit) (Pair (Some (Err (Reset))) true))",
    );
}

#[test]
fn a_dropped_conn_reads_as_eof() {
    seeds(
        "(scope (fn (s) (let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (t (spawn s (fn () (let ((c (ok (tcp-connect \"127.0.0.1\" (port-of l))))) unit)))) (sc (ok (tcp-accept l)))) (tcp-read sc 10))))",
        "(Ok #x\"\")",
    );
}

#[test]
fn the_virtual_clock_follows_real_time_while_a_task_waits_on_the_network() {
    let src = format!(
        "(let ({PAIR} (t0 (now-ms)) (r (timeout 300 (fn () (tcp-read sc 10)))) (t1 (now-ms)) (v (tcp-close c))) (Pair r (>= (- t1 t0) 300)))"
    );
    for seed in 0..5 {
        let start = std::time::Instant::now();
        assert_eq!(
            value_with(ECHO, &src, seed),
            "(Pair (None) true)",
            "seed {seed}"
        );
        let took = start.elapsed();
        assert!(
            took >= Duration::from_millis(250) && took < Duration::from_secs(5),
            "seed {seed}: {took:?}"
        );
    }
}

#[test]
fn sockets_close_when_the_eval_ends() {
    use std::io::Read;
    let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = l.local_addr().unwrap().port();
    let v = value(&format!("(tcp-connect \"127.0.0.1\" {port})"));
    assert!(
        v.starts_with("(Ok <conn 127.0.0.1:") && v.ends_with(&format!(" -> 127.0.0.1:{port}>)")),
        "{v}"
    );
    let (mut s, _) = l.accept().unwrap();
    s.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
    let mut buf = Vec::new();
    s.read_to_end(&mut buf)
        .expect("the eval's socket was closed when it ended");
    assert!(buf.is_empty());
}

#[test]
fn too_many_sockets_fault() {
    let four = Config {
        max_sockets: 4,
        ..cfg(0)
    };
    let listen = "(ok (tcp-listen \"127.0.0.1\" 0))";
    let src = format!(
        "(let ((a {listen}) (b {listen}) (c {listen}) (d {listen}) (e {listen})) (Pair (Pair a b) (Pair (Pair c d) e)))"
    );
    assert_eq!(fault_with(ECHO, &src, &four), "eval.too_many_sockets");
    // A connect and an accept count too.
    let two = Config {
        max_sockets: 2,
        ..cfg(0)
    };
    let src = "(let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (sc (tcp-accept l))) (Pair c sc))";
    assert_eq!(fault_with(ECHO, src, &two), "eval.too_many_sockets");
    let one = Config {
        max_sockets: 1,
        ..cfg(0)
    };
    let src = "(let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (c (tcp-connect \"127.0.0.1\" (port-of l)))) (Pair l c))";
    assert_eq!(fault_with(ECHO, src, &one), "eval.too_many_sockets");
}

#[test]
fn bad_read_sizes_fault() {
    for n in ["0", "1048577"] {
        let src = format!(
            "(let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (c (ok (tcp-connect \"127.0.0.1\" (port-of l)))) (r (tcp-read c {n}))) (Pair l r))"
        );
        assert_eq!(fault_with(ECHO, &src, &cfg(0)), "net.bad_size", "{n}");
    }
}

/// A `timeout` around a resolution ends on time (spec §3.3): the resolver thread is slowed to
/// 3 s, and both a connect and a lookup by name are withdrawn after 200 ms. No real DNS:
/// `localhost` resolves locally, and the timeout fires while the lookup is still delayed.
#[test]
fn a_timeout_withdraws_a_slow_resolution() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(ECHO).unwrap_or_else(|ds| panic!("{ds:#?}"));
    let src = "(let ((l (ok (tcp-listen \"127.0.0.1\" 0))) (p (port-of l)) (a (timeout 200 (fn () (match (tcp-connect \"localhost\" p) ((Ok x) true) ((Err e) false))))) (b (timeout 200 (fn () (match (net-resolve \"localhost\") ((Ok xs) (array-length xs)) ((Err e) -1)))))) (Pair a b))";
    for seed in 0..5 {
        let cfg = Config {
            resolve_delay_ms: 3000,
            ..cfg(seed)
        };
        let start = std::time::Instant::now();
        let v = match eval(&c, src, &cfg)
            .unwrap_or_else(|ds| panic!("{ds:#?}"))
            .outcome
        {
            EvalOutcome::Value(v) => v,
            o => panic!("seed {seed}: {o:?}"),
        };
        let took = start.elapsed();
        assert_eq!(v, "(Pair (None) (None))", "seed {seed}");
        assert!(took < Duration::from_millis(1500), "seed {seed}: {took:?}");
    } // The delay is real: a lookup given time to finish waits it out.
    let cfg = Config {
        resolve_delay_ms: 300,
        ..cfg(0)
    };
    let start = std::time::Instant::now();
    let src =
        "(timeout 5000 (fn () (match (net-resolve \"localhost\") ((Ok xs) true) ((Err e) true))))";
    let v = match eval(&c, src, &cfg)
        .unwrap_or_else(|ds| panic!("{ds:#?}"))
        .outcome
    {
        EvalOutcome::Value(v) => v,
        o => panic!("{o:?}"),
    };
    assert_eq!(v, "(Some true)");
    assert!(
        start.elapsed() >= Duration::from_millis(300),
        "{:?}",
        start.elapsed()
    );
}

/// Without the delay, a name resolves on its thread and the task picks the result up.
#[test]
fn a_name_resolves_off_the_scheduler() {
    use std::net::ToSocketAddrs;
    let Ok(addrs) = ("localhost", 0u16).to_socket_addrs() else {
        eprintln!("skipped: localhost doesn't resolve");
        return;
    };
    let want: Vec<String> = addrs.map(|a| format!("\"{}\"", a.ip())).collect();
    for seed in 0..5 {
        assert_eq!(
            value_with("", "(net-resolve \"localhost\")", seed),
            format!("(Ok (array {}))", want.join(" ")),
            "seed {seed}"
        );
    }
}

/// A lookup that finds every resolver slot taken waits for one instead of resolving on the
/// scheduler's thread, so a `timeout` still withdraws it on time. One slot (the hidden
/// `max_resolvers` hook), a 3 s resolver and two concurrent lookups under `(timeout 200 …)`:
/// one holds the slot, the other waits for it, and both end after 200 ms, as the program
/// measures it (the virtual clock follows real time while a lookup waits).
#[test]
fn a_lookup_at_the_resolver_cap_waits_and_is_cancellable() {
    let src = "(let ((t0 (now-ms)) (r (scope (fn (s) (let ((a (spawn s (fn () (timeout 200 (fn () (match (net-resolve \"localhost\") ((Ok xs) 1) ((Err e) 2))))))) (b (timeout 200 (fn () (match (net-resolve \"localhost\") ((Ok xs) 1) ((Err e) 2)))))) (Pair (await a) b))))) (d (- (now-ms) t0))) (Pair r (< d 1500)))";
    let c = Codebase::open_in_memory().unwrap();
    for seed in 0..5 {
        let cfg = Config {
            resolve_delay_ms: 3000,
            max_resolvers: Some(1),
            ..cfg(seed)
        };
        let v = match eval(&c, src, &cfg)
            .unwrap_or_else(|ds| panic!("{ds:#?}"))
            .outcome
        {
            EvalOutcome::Value(v) => v,
            o => panic!("seed {seed}: {o:?}"),
        };
        assert_eq!(v, "(Pair (Pair (None) (None)) true)", "seed {seed}");
    }
}

/// A queued lookup runs once the slot frees up: with one slot and a 200 ms resolver, two
/// concurrent lookups both succeed, one after the other: about 400 ms, where side by side they
/// would take about 200. The bound is 300 ms because the program's clock follows real time only
/// while a task waits (plan A18), so the moments both tasks are runnable between the lookups
/// don't count (about 25 ms on Linux).
#[test]
fn a_queued_lookup_runs_when_a_slot_frees_up() {
    use std::net::ToSocketAddrs;
    if ("localhost", 0u16).to_socket_addrs().is_err() {
        eprintln!("skipped: localhost doesn't resolve");
        return;
    }
    let src = "(let ((t0 (now-ms)) (r (scope (fn (s) (let ((a (spawn s (fn () (match (net-resolve \"localhost\") ((Ok xs) true) ((Err e) false))))) (b (match (net-resolve \"localhost\") ((Ok xs) true) ((Err e) false)))) (Pair (await a) b))))) (d (- (now-ms) t0))) (Pair r (>= d 300)))";
    let c = Codebase::open_in_memory().unwrap();
    for seed in 0..5 {
        let cfg = Config {
            resolve_delay_ms: 200,
            max_resolvers: Some(1),
            ..cfg(seed)
        };
        let v = match eval(&c, src, &cfg)
            .unwrap_or_else(|ds| panic!("{ds:#?}"))
            .outcome
        {
            EvalOutcome::Value(v) => v,
            o => panic!("seed {seed}: {o:?}"),
        };
        assert_eq!(v, "(Pair (Pair true true) true)", "seed {seed}");
    }
}
