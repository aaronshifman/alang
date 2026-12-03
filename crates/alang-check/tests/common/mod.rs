//! Helpers shared by the proving tests.
#![allow(dead_code)]

use std::time::Duration;

use alang_check::prove::ProveConfig;
use alang_store::Codebase;

pub const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))
(def abs (fn (n) (if (< n 0) (- 0 n) n)))
(def max (fn (a b) (if (< a b) b a)))";

pub fn cb(extra: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    if !extra.is_empty() {
        c.define(extra).unwrap_or_else(|d| panic!("{d:?}"));
    }
    c
}

pub fn cfg() -> ProveConfig {
    ProveConfig {
        time: Duration::from_secs(20),
        ..ProveConfig::default()
    }
}

/// A forged modular proof row (V6 A9) of `name`, keyed by `Hash([k; 32])`: a key no real query
/// has, so it is never valid, only stored, merged and forgotten.
pub fn modular_row(k: u8, name: &str) -> alang_store::ModularRecord {
    alang_store::ModularRecord {
        key: alang_store::Hash([k; 32]),
        prop_name: name.into(),
        method: "smt".into(),
        solver: "z3 test".into(),
        encoding: alang_smt::ENCODING_VERSION,
        assumptions: "[]".into(),
        callees: "[\"f\"]".into(),
        axioms: String::new(),
    }
}
