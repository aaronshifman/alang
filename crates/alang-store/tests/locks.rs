use alang_store::{Codebase, Kind, LockState};

const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def ok? (fn (xs) true))
(def id (fn (xs) xs))
(spec id : (forall (a) (-> (List a) (List a)))
  (prop same (fn (xs) (eq (id xs) xs)))
  (prop ok (fn (xs) (ok? (id xs)))))
(law l (fn (x) (eq x x)))";

fn cb() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    c
}

#[test]
fn locking_a_spec_locks_each_property() {
    let mut c = cb();
    let locked = c.lock("id").unwrap();
    let names: Vec<&str> = locked.iter().map(|l| l.name.as_str()).collect();
    assert_eq!(names, ["id/ok", "id/same"]);
    assert!(
        locked
            .iter()
            .all(|l| l.kind == Kind::Spec && l.state == LockState::Locked)
    );
    assert_eq!(c.lock("l").unwrap()[0].kind, Kind::Law);
    assert_eq!(c.locks().unwrap().len(), 3);
    assert_eq!(
        c.lock_state(Kind::Spec, "id/ok").unwrap(),
        Some(LockState::Locked)
    );
    assert_eq!(c.unlock("id/same").unwrap(), ["id/same"]);
    assert_eq!(c.locks().unwrap().len(), 2);
    assert_eq!(c.lock_state(Kind::Spec, "id/same").unwrap(), None);
    assert!(c.unlock("id/same").unwrap().is_empty());
    assert_eq!(c.lock("nope").unwrap_err().code, "store.not_found");
    // A definition without a spec has nothing to lock.
    assert_eq!(c.lock("ok?").unwrap_err().code, "store.not_found");
}

#[test]
fn locks_survive_reopening() {
    let dir = std::env::temp_dir().join(format!("alang-locks-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("c.db");
    {
        let mut c = Codebase::open(&path).unwrap();
        c.define(BASE).unwrap();
        c.lock("l").unwrap();
    }
    let c = Codebase::open(&path).unwrap();
    let ls = c.locks().unwrap();
    assert_eq!(ls.len(), 1);
    assert_eq!(ls[0].name, "l");
    assert!(ls[0].locked_at.ends_with('Z'), "{}", ls[0].locked_at);
    let _ = std::fs::remove_dir_all(&dir);
}
