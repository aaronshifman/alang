use alang_store::{CheckRecord, Codebase, Hash, MemberRef};

fn temp(tag: &str) -> std::path::PathBuf {
    let dir =
        std::env::temp_dir().join(format!("alang-store-evidence-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn record(prop: MemberRef, evidence: &str, bound: Option<u32>, complete: bool) -> CheckRecord {
    CheckRecord {
        prop,
        implementation: None,
        status: "passed".into(),
        trials: 40,
        seed: 0,
        counterexample: None,
        fault: None,
        discarded: None,
        evidence: evidence.into(),
        bound,
        complete,
        generator: 0,
    }
}

#[test]
fn check_records_keep_their_generator_version() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(law l (fn (x) (eq x x)))").unwrap();
    let p = c.props().unwrap().remove(0).member;
    let mut r = record(p, "sampled", None, false);
    r.generator = 7;
    c.record_check(&r).unwrap();
    assert_eq!(c.check_record(p, None).unwrap().unwrap().generator, 7);
}

#[test]
fn check_records_keep_their_evidence() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(law small (fn (n) (< n 101)))").unwrap();
    let p = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == "small")
        .unwrap();
    let r = record(p.member, "exhaustive", Some(4), false);
    c.record_check(&r).unwrap();
    assert_eq!(c.check_record(p.member, None).unwrap(), Some(r));
    let r = record(p.member, "exhaustive", Some(0), true);
    c.record_check(&r).unwrap();
    assert_eq!(c.check_record(p.member, None).unwrap(), Some(r));
}

#[test]
fn an_old_checks_table_gains_the_columns() {
    let dir = temp("migrate");
    let path = dir.join("c.db");
    let ex = MemberRef {
        hash: Hash([1; 32]),
        idx: 0,
    };
    let sampled = MemberRef {
        hash: Hash([2; 32]),
        idx: 0,
    };
    let failed = MemberRef {
        hash: Hash([3; 32]),
        idx: 0,
    };
    let conn = rusqlite::Connection::open(&path).unwrap();
    conn.execute_batch(
        "CREATE TABLE checks (prop_hash BLOB NOT NULL, prop_idx INTEGER NOT NULL, impl_hash BLOB NOT NULL,
         impl_idx INTEGER NOT NULL, status TEXT NOT NULL, trials INTEGER NOT NULL, seed INTEGER NOT NULL,
         counterexample TEXT, fault TEXT, PRIMARY KEY (prop_hash, prop_idx, impl_hash, impl_idx));",
    )
    .unwrap();
    for (m, status, trials) in [
        (ex, "passed", 1),
        (sampled, "passed", 100),
        (failed, "failed", 1),
    ] {
        conn.execute(
            "INSERT INTO checks VALUES (?1, 0, X'', 0, ?2, ?3, 5, NULL, NULL)",
            rusqlite::params![&m.hash.0[..], status, trials],
        )
        .unwrap();
    }
    drop(conn);
    let c = Codebase::open(&path).unwrap();
    let get = |m| c.check_record(m, None).unwrap().unwrap();
    assert_eq!(
        (get(ex).evidence.as_str(), get(ex).bound, get(ex).complete),
        ("example", None, false)
    );
    assert_eq!(get(sampled).evidence, "sampled");
    assert_eq!(get(failed).evidence, "sampled");
    drop(c);
    // Opening again changes nothing.
    let c = Codebase::open(&path).unwrap();
    assert_eq!(
        c.check_record(ex, None).unwrap().unwrap().evidence,
        "example"
    );
    drop(c);
    let _ = std::fs::remove_dir_all(&dir);
}
