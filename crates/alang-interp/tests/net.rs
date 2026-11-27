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
