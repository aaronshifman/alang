//! C5b A5: a snapshot of a std image is cheap enough to take on the worker for every `check`.

use std::time::{Duration, Instant};

use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;

/// The limit on one snapshot (median of 5) of a std image, in a debug build. Measured in
/// Task 1: see the plan's A5.
const SNAPSHOT_LIMIT: Duration = Duration::from_millis(50);

/// Asserts that `cb` (with std installed) snapshots completely, within the limit.
fn snapshots_within_the_limit(cb: &Codebase, what: &str) {
    // The copy is complete: std's names resolve in it.
    let snap = cb.snapshot().unwrap();
    assert!(!snap.ls("lib.std.").unwrap().is_empty());
    let mut times: Vec<Duration> = (0..5)
        .map(|_| {
            let t = Instant::now();
            let s = cb.snapshot().unwrap();
            let d = t.elapsed();
            drop(s);
            d
        })
        .collect();
    times.sort();
    let median = times[2];
    eprintln!("{what} std image snapshot: median {median:?} (all {times:?})");
    assert!(
        median < SNAPSHOT_LIMIT,
        "{what}: median {median:?} over {SNAPSHOT_LIMIT:?}"
    );
}

#[test]
fn a_std_image_snapshots_within_its_limit() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.install(&std_bundle(), None, BUILTIN).unwrap();
    snapshots_within_the_limit(&cb, "in-memory");
}

/// The server's image is a file: the backup reads it through the page cache.
#[test]
fn a_std_file_image_snapshots_within_its_limit() {
    let dir = std::env::temp_dir().join(format!("alang-mcp-snapshot-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let mut cb = Codebase::open(dir.join("code.db")).unwrap();
    cb.install(&std_bundle(), None, BUILTIN).unwrap();
    snapshots_within_the_limit(&cb, "file");
    drop(cb);
    let _ = std::fs::remove_dir_all(&dir);
}
