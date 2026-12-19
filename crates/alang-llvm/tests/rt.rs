//! C unit tests of runtime internals: each tests/rt/<name>.c includes runtime.c and prints `ok`.

use std::process::Command;

use alang_llvm::find_clang;

fn rt_test(name: &str, extra: &[&str], run_prefix: &[&str]) {
    let Some(clang) = find_clang() else {
        eprintln!("warning: clang not found; skipping runtime unit tests");
        return;
    };
    let dir = tempfile::Builder::new()
        .prefix(&format!("alang-rt-{name}-"))
        .tempdir()
        .unwrap();
    let exe = dir.path().join(name);
    let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/rt/{name}.c"));
    let o = Command::new(clang)
        .args(["-O2", "-std=c11", "-fexceptions", "-DALANG_FMT_TEST", "-I"])
        .arg(env!("CARGO_MANIFEST_DIR"))
        .arg(&src)
        .args(extra)
        .arg("-o")
        .arg(&exe)
        .args(["-lm", "-lpthread"])
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let mut cmd = match run_prefix.split_first() {
        Some((p, rest)) => {
            let mut c = Command::new(p);
            c.args(rest).arg(&exe);
            c
        }
        None => Command::new(&exe),
    };
    let o = cmd.output().unwrap();
    assert_eq!(
        (String::from_utf8_lossy(&o.stdout).as_ref(), o.status.code()),
        ("ok\n", Some(0)),
        "{name}: {}",
        String::from_utf8_lossy(&o.stderr)
    );
}

#[test]
fn header_bits_marking_and_atomic_rc() {
    rt_test("header", &[], &[]);
}

/// A23: every NaN is one value to the runtime's `eq`, `compare` and `hash`, whatever its bits.
#[test]
fn every_nan_is_one_value() {
    rt_test("floats", &[], &[]);
}

/// R14: a failed `realloc` in `array-push` faults with the array left whole.
#[test]
fn a_failed_array_growth_keeps_the_array() {
    rt_test("grow", &[], &[]);
}

/// P2: the array field offsets and layout flag emit.rs relies on, and bit-packed (Array Bool)
/// reads, writes, growth, freeing, show, eq, compare and hash; P4: likewise packed (Array Char).
#[test]
fn packed_bool_arrays_and_the_array_layout() {
    rt_test("arrays", &[], &[]);
}

/// A1: the cycle check's path stays exact past its linear scan (hash set inserts and deletes).
#[test]
fn a_walks_path_matches_a_model() {
    rt_test("path", &[], &[]);
}

#[test]
fn the_runtime_is_thread_safe() {
    rt_test("threads", &[], &[]);
}

#[test]
fn fibers_switch_and_keep_registers() {
    rt_test("fiber", &[], &[]);
    // On Apple silicon, also check the x86_64 routine under Rosetta when it is installed.
    if cfg!(all(target_os = "macos", target_arch = "aarch64"))
        && Command::new("arch")
            .args(["-x86_64", "/usr/bin/true"])
            .status()
            .is_ok_and(|s| s.success())
    {
        rt_test("fiber", &["-arch", "x86_64"], &["arch", "-x86_64"]);
    }
}

#[test]
fn the_deque_loses_nothing_under_stealing() {
    rt_test("deque", &[], &[]);
}

#[test]
fn unwinding_through_c_frames() {
    rt_test("unwind", &[], &[]);
    // The x86_64 unwinder and catch point too, under Rosetta when it is installed.
    if cfg!(all(target_os = "macos", target_arch = "aarch64"))
        && Command::new("arch")
            .args(["-x86_64", "/usr/bin/true"])
            .status()
            .is_ok_and(|s| s.success())
    {
        rt_test("unwind", &["-arch", "x86_64"], &["arch", "-x86_64"]);
    }
}

#[test]
fn handler_fibers_switch_unwind_and_drop() {
    rt_test("handlers", &[], &[]);
    // The x86_64 trampoline and catch point too, under Rosetta when it is installed.
    if cfg!(all(target_os = "macos", target_arch = "aarch64"))
        && Command::new("arch")
            .args(["-x86_64", "/usr/bin/true"])
            .status()
            .is_ok_and(|s| s.success())
    {
        rt_test("handlers", &["-arch", "x86_64"], &["arch", "-x86_64"]);
    }
}
