//! A TLS echo server for sanitizer runs of TLS programs (N6 plan, Task 12): a program built with
//! ALANG_SANITIZE has no Rust test server, and alang has no `tls-accept`.
//!
//!   tls-echo CA-PEM-FILE
//!
//! Makes a fresh test CA and a `localhost`/`127.0.0.1` leaf, writes the CA's PEM to CA-PEM-FILE,
//! prints the loopback port it listens on (one line), and serves `Mode::Echo` until killed.

use alang_tls_testkit::{Ca, Mode, Validity, serve};

fn main() {
    let Some(path) = std::env::args().nth(1) else {
        eprintln!("usage: tls-echo CA-PEM-FILE");
        std::process::exit(2);
    };
    let ca = Ca::new("alang tls-echo CA");
    let leaf = ca.leaf(&["localhost", "127.0.0.1"], Validity::Good);
    if let Err(e) = std::fs::write(&path, &ca.pem) {
        eprintln!("tls-echo: {path}: {e}");
        std::process::exit(1);
    }
    let server = serve(&leaf, Mode::Echo);
    // The port goes out after the PEM is written, so a reader of it can use both.
    println!("{}", server.port);
    loop {
        std::thread::park();
    }
}
