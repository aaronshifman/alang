//! The SQLite schema and low-level row access. Every function takes a `&Connection`; a
//! `Savepoint` dereferences to one.

use alang_syntax::Diagnostic;
use rusqlite::{Connection, OptionalExtension, Row, params};

use crate::hash::Hash;

pub(crate) type DbResult<T> = Result<T, Diagnostic>;

pub(crate) fn internal(e: impl std::fmt::Display) -> Diagnostic {
    Diagnostic::new("internal", format!("codebase error: {e}"))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Kind {
    Data,
    Term,
    /// One property of a spec, named `target/prop`.
    Spec,
    Law,
    /// `(assume-total NAME)`, named after the definition it is about (plan A11).
    Assumption,
    /// A user effect (V7, H13): its own group of one member, following the data paths.
    Effect,
}

impl Kind {
    pub const ALL: [Kind; 6] = [
        Kind::Data,
        Kind::Term,
        Kind::Spec,
        Kind::Law,
        Kind::Assumption,
        Kind::Effect,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            Kind::Data => "data",
            Kind::Term => "term",
            Kind::Spec => "spec",
            Kind::Law => "law",
            Kind::Assumption => "assumption",
            Kind::Effect => "effect",
        }
    }

    /// Specs' properties and laws: stored as definition groups, but in their own namespaces.
    pub fn is_prop(self) -> bool {
        matches!(self, Kind::Spec | Kind::Law)
    }

    /// Data types and effects: type-level names, which share the type namespace and follow the
    /// same paths through rename, view, listing, export and libraries (H13).
    pub fn is_type_level(self) -> bool {
        matches!(self, Kind::Data | Kind::Effect)
    }

    /// Spec properties, laws and assumptions: the rows a human can lock.
    pub fn is_lockable(self) -> bool {
        matches!(self, Kind::Spec | Kind::Law | Kind::Assumption)
    }

    pub(crate) fn parse(s: &str) -> DbResult<Kind> {
        match s {
            "data" => Ok(Kind::Data),
            "term" => Ok(Kind::Term),
            "spec" => Ok(Kind::Spec),
            "law" => Ok(Kind::Law),
            "assumption" => Ok(Kind::Assumption),
            "effect" => Ok(Kind::Effect),
            _ => Err(internal(format!("unknown kind `{s}`"))),
        }
    }
}

/// A member of a stored group: the `idx`-th data type or definition of group `hash`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct MemberRef {
    pub hash: Hash,
    pub idx: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct MemberRow {
    pub kind: Kind,
    /// The name it was defined under (for `Name#hash` display once unnamed).
    pub display_name: String,
    /// Canonical source of its defining form; re-checked on updates.
    pub source: String,
    /// For data types: whether the type is first-order.
    pub first_order: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogEntry {
    pub kind: Kind,
    pub name: String,
    pub old: Option<MemberRef>,
    pub new: Option<MemberRef>,
    pub cause: String,
}

/// A cached check result: one property member checked against one implementation member
/// (`None` for a law, or for a spec whose definition does not exist).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckRecord {
    pub prop: MemberRef,
    pub implementation: Option<MemberRef>,
    /// `passed`, `failed`, `budget_exceeded`, `unimplemented` or `type_mismatch`.
    pub status: String,
    pub trials: u32,
    pub seed: u64,
    /// A JSON array of the shrunk inputs' sources.
    pub counterexample: Option<String>,
    /// `code: message` of the fault (or reason) behind a failure.
    pub fault: Option<String>,
    /// For a conditional property (`(if PRE BODY true)`): the generated trials whose `PRE` was
    /// false. `None` for other properties.
    pub discarded: Option<u32>,
    /// How strong the evidence is: `example`, `sampled`, `exhaustive` or `proved`.
    pub evidence: String,
    /// For `exhaustive`: every input of size at most this ran (for a failure, the
    /// counterexample's size). `None` otherwise.
    pub bound: Option<u32>,
    /// For `exhaustive`: the inputs that ran are all the inputs there are. Stored as
    /// `COMPLETE_VERSION`; a claim stored by an older evidence version reads as `false`.
    pub complete: bool,
    /// The sampler version (`alang_check::GENERATOR_VERSION`) that produced a sampled verdict; 0
    /// for records older than N5a.
    pub generator: u32,
}

const SCHEMA: &str = "
CREATE TABLE IF NOT EXISTS groups (hash BLOB PRIMARY KEY, kind TEXT NOT NULL, bytes BLOB NOT NULL);
CREATE TABLE IF NOT EXISTS members (
  hash BLOB NOT NULL, idx INTEGER NOT NULL, kind TEXT NOT NULL, display_name TEXT NOT NULL,
  source TEXT NOT NULL, first_order INTEGER NOT NULL, PRIMARY KEY (hash, idx));
CREATE TABLE IF NOT EXISTS names (
  kind TEXT NOT NULL, name TEXT NOT NULL, hash BLOB NOT NULL, idx INTEGER NOT NULL, source TEXT NOT NULL,
  PRIMARY KEY (kind, name));
CREATE TABLE IF NOT EXISTS name_log (
  seq INTEGER PRIMARY KEY AUTOINCREMENT, kind TEXT NOT NULL, name TEXT NOT NULL,
  old_hash BLOB, old_idx INTEGER, new_hash BLOB, new_idx INTEGER, cause TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS deps (
  from_hash BLOB NOT NULL, from_idx INTEGER NOT NULL, to_hash BLOB NOT NULL, to_idx INTEGER NOT NULL,
  PRIMARY KEY (from_hash, from_idx, to_hash, to_idx));
CREATE INDEX IF NOT EXISTS deps_to ON deps(to_hash, to_idx);
CREATE INDEX IF NOT EXISTS names_target ON names(kind, hash, idx);
CREATE TABLE IF NOT EXISTS todo (kind TEXT NOT NULL, name TEXT NOT NULL, reason TEXT NOT NULL, PRIMARY KEY (kind, name));
-- V8: a pending conformance row `HANDLER/LAW`, never bound because it failed to prepare when its
-- law was new: it has only a todo entry, and this row records the effect it conforms to.
CREATE TABLE IF NOT EXISTS pending_conforms (row TEXT PRIMARY KEY, effect TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS checks (
  prop_hash BLOB NOT NULL, prop_idx INTEGER NOT NULL, impl_hash BLOB NOT NULL, impl_idx INTEGER NOT NULL,
  status TEXT NOT NULL, trials INTEGER NOT NULL, seed INTEGER NOT NULL, counterexample TEXT, fault TEXT, discarded INTEGER,
  evidence TEXT NOT NULL DEFAULT 'sampled', bound INTEGER, complete INTEGER NOT NULL DEFAULT 0,
  generator INTEGER NOT NULL DEFAULT 0,
  PRIMARY KEY (prop_hash, prop_idx, impl_hash, impl_idx));
CREATE TABLE IF NOT EXISTS proofs (
  prop_hash BLOB NOT NULL, prop_idx INTEGER NOT NULL, impl_hash BLOB NOT NULL, impl_idx INTEGER NOT NULL,
  method TEXT NOT NULL, solver TEXT NOT NULL, encoding INTEGER NOT NULL, assumptions TEXT NOT NULL,
  PRIMARY KEY (prop_hash, prop_idx, impl_hash, impl_idx));
CREATE TABLE IF NOT EXISTS modular_proofs (
  key BLOB PRIMARY KEY, prop_name TEXT NOT NULL, method TEXT NOT NULL, solver TEXT NOT NULL,
  encoding INTEGER NOT NULL, assumptions TEXT NOT NULL, callees TEXT NOT NULL,
  axioms TEXT NOT NULL DEFAULT '');
CREATE INDEX IF NOT EXISTS modular_proofs_by_name ON modular_proofs (prop_name);
CREATE TABLE IF NOT EXISTS precondition_checks (caller_hash BLOB NOT NULL, caller_idx INTEGER NOT NULL, key BLOB NOT NULL, solver TEXT NOT NULL, encoding INTEGER NOT NULL, warnings TEXT NOT NULL, PRIMARY KEY (caller_hash, caller_idx, key));
CREATE TABLE IF NOT EXISTS counterexamples (
  prop_hash BLOB NOT NULL, prop_idx INTEGER NOT NULL, args TEXT NOT NULL,
  PRIMARY KEY (prop_hash, prop_idx, args));
CREATE TABLE IF NOT EXISTS notes (
  kind TEXT NOT NULL, name TEXT NOT NULL, id INTEGER NOT NULL, text TEXT NOT NULL,
  created TEXT NOT NULL, at_hash BLOB NOT NULL, at_idx INTEGER NOT NULL,
  PRIMARY KEY (kind, name, id));
CREATE TABLE IF NOT EXISTS note_seq (
  kind TEXT NOT NULL, name TEXT NOT NULL, next INTEGER NOT NULL, PRIMARY KEY (kind, name));
CREATE TABLE IF NOT EXISTS locks (
  kind TEXT NOT NULL, name TEXT NOT NULL, at_hash BLOB NOT NULL, at_idx INTEGER NOT NULL,
  locked_at TEXT NOT NULL, source TEXT NOT NULL, PRIMARY KEY (kind, name));
CREATE TABLE IF NOT EXISTS adequacy (
  spec_key BLOB NOT NULL, impl_hash BLOB NOT NULL, impl_idx INTEGER NOT NULL, config TEXT NOT NULL,
  trials INTEGER NOT NULL, result TEXT NOT NULL, PRIMARY KEY (spec_key, impl_hash, impl_idx, config));
CREATE TABLE IF NOT EXISTS libs (
  mount TEXT PRIMARY KEY, name TEXT NOT NULL, version TEXT NOT NULL,
  state BLOB NOT NULL, source TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS holes (
  hash BLOB NOT NULL, idx INTEGER NOT NULL, count INTEGER NOT NULL, PRIMARY KEY (hash, idx));
";

/// The image format: 1 = effect rows (V3), 2 = user effects (V7), 3 = Bytes literals (B1),
/// 4 = N4's prelude names (NetError, Conn, Listener) and net builtins, 5 = S1's argument order
/// (builtins and std take their subject last), 6 = data options (L1), 7 = N6's prelude names
/// (TlsError, TlsConn) and TLS builtins, 8 = Y1's keywords (`do cond else ->>`), 9 = N7a's
/// builtins catch-fault, within and real-path, 10 = LR1's keyword `letrec` and the letrec form,
/// 11 = V8's effect laws and conformances, 12 = TH1's typed holes. Images below `REWRITE_BELOW`
/// (0 to 4) are `store.needs_rewrite`; images from `REWRITE_BELOW` up to the one before the
/// current format (5 to 11) are `store.needs_migration`, and `alang migrate` copies them by
/// export and import, so every source is resolved and inferred again by this alang.
///
/// Format 11 adds the table `pending_conforms(row, effect)` (a conformance row that waits in
/// todo, with the effect it conforms to) and moves no hash: it marks the images that may hold
/// effect-law rows (`EFFECT/LAW`, stored as `(effect-law …)`) and conformance rows (`HANDLER/LAW`,
/// stored as `(conforms …)`), which older alangs can't parse, so an older alang refuses the image
/// (`refuse_newer`) instead of failing on a re-check. Older images hold neither, and V8 reserves
/// no word (`effect-law` and `conforms` head top-level forms only, so they stay names), so `alang
/// migrate` scans nothing new; the copy gets the table from the schema (`CREATE TABLE IF NOT
/// EXISTS`), as any new or current-format image does.
///
/// Format 12 (TH1) adds expression tag 15 (`HOLE_TAG`, a typed hole) and the `holes` table (a
/// row for each member that holds holes or reaches one, with its own count). Older images hold
/// neither. The encoding of hole-free code is unchanged, so a migrated definition keeps its
/// hash unless its source no longer reads the same. A source that used a symbol with a segment
/// starting with `?` would re-read as a hole (or fail to), so `alang migrate` refuses an older
/// image whose sources do (`keywords.rs`).
///
/// Format 10 adds no table or column and moves no hash: it marks the images written since
/// `letrec` became a keyword (LR1). An older image's sources may use it as a name, so `alang
/// migrate` refuses a format-9 or older image whose sources do (`keywords.rs`), scanning it only
/// for the keywords reserved since its format. Format-10 and newer images may hold expression
/// tag 14 (the letrec form), which older alangs can't decode.
///
/// Format 9 adds no table or column: it marks the images written since `catch-fault`, `within`
/// and `real-path` became built-ins, so `alang migrate` refuses a format-8 or older image whose
/// names clash with them (`refuse_late_builtins`), and no hash moves.
///
/// Format 8 adds no table or column and moves no hash: it marks the images written since `do`,
/// `cond`, `else` and `->>` became keywords. An older image's sources may use them as names, and
/// a stored source is re-parsed whenever its definition is re-checked, so `alang migrate` refuses
/// a format-7 or older image whose current sources use one (`keywords.rs`), libraries' included,
/// with every use listed. A newer image's sources may print a discarding `let` as `(do …)`, so
/// only images below `KEYWORDS_SINCE` are scanned.
///
/// Format 7 adds no table or column: it marks the images that hold the tls prelude group
/// (TlsError, a third group, so no existing hash moved), so a format-6 image is refused before
/// anything is written (read-only ones included) rather than having the group installed on
/// open, and `alang migrate` refuses one whose names clash with N6's (`refuse_late_builtins`).
///
/// Format 6 adds no table or column. Its `HData` may hold options (`opaque`, `generate-via`,
/// `canonical-via`), which older alangs can't decode, and `eq`, `compare`, `hash` and `show`
/// call a type's canonical-via function. L1's Task 12b (heap reads at type variables carry
/// `div`) also changed inference: the variable may become a canonical-via type that holds a
/// function. So a stored format-5 scheme can differ from its re-inference, and with
/// it the definition's hash and its dependents'. `alang migrate` re-infers every definition and
/// re-points fresh locks and notes at the new members. A migrated image keeps its std copy
/// (0.4.0, whose Map and Set are not opaque) until `alang lib upgrade lib.std builtin`, which
/// puts user code that takes them apart or builds them outside `std.map` or `std.set` in todo
/// with `resolve.opaque_ctor`.
///
/// Format 5 adds no table or column: its stored sources call builtins and std in the new order.
/// Format 4 adds no table or column either: it marks the images that hold the net prelude
/// group, so a format-3 image is refused before anything is written (read-only ones included)
/// rather than having the group installed on open. B1 also changed what `eq`, `compare`, `hash`
/// and `show` do on floats (every NaN one value, A23; `#nan`/`#inf` text), which can flip a
/// property's verdict. No check or adequacy cache key covers that, and none needs to: `migrate`
/// exports and imports sources (with notes, locks and library sources), never check,
/// counterexample or adequacy records, so no record made before B1 (or L1) reaches a newer
/// image. No cache key covers builtin semantics at all, so any future change to what a builtin
/// does must ship with an image bump or a new cache key component.
pub const IMAGE_VERSION: i64 = HOLES_SINCE;

/// The first image format whose images are post-Y1: since it, `do`, `cond`, `else` and `->>`
/// are keywords. `alang migrate` scans only older images for them (`keywords.rs`): a newer one
/// prints `(do …)` legitimately. Keep this literal when IMAGE_VERSION moves on later bumps.
pub const KEYWORDS_SINCE: i64 = 8;

/// The first image format whose images are post-LR1: since it, `letrec` is a keyword. `alang
/// migrate` scans only older images for it (`keywords.rs`): a newer one may hold the letrec form.
/// Keep this literal when IMAGE_VERSION moves on later bumps.
pub const LETREC_SINCE: i64 = 10;

/// The first image format whose images are post-TH1: since it, a symbol that starts with `?` is
/// a typed hole. `alang migrate` scans only older images for such symbols (`keywords.rs`). Keep
/// this literal when IMAGE_VERSION moves on later bumps.
pub const HOLES_SINCE: i64 = 12;

/// Images below this format were written before S1 reordered builtin and std arguments: their
/// stored sources call them in the old order, and no automatic migration rewrites them (S1 spec
/// O-4). `alang migrate` would copy those sources unchanged, so it refuses them too.
pub(crate) const REWRITE_BELOW: i64 = 5;

/// What to do with an image (or export) from before S1.
pub const REWRITE_HINT: &str = "export it with the alang that made it (`alang export --codebase \
     OLD DIR`), edit the sources to the new order (an operation takes the value it works on last: \
     (take n xs), (map-put k v m), (send v ch), (write-file text path)), change the first line of \
     DIR/.alang-export to `alang-export 2`, delete DIR/libs/lib/std (the new image gets the current \
     std), edit and re-mark any other bundle under DIR/libs the same way, then `alang import \
     --codebase NEW DIR` into a new image; when it refuses a bundle with lib.state_mismatch, set \
     `state` in that bundle's lib.toml (and in its parent's [deps.NAME] entry, if nested) to the \
     hash the error reports and import again";

pub(crate) fn needs_rewrite(found: i64) -> Diagnostic {
    Diagnostic::new(
        "store.needs_rewrite",
        format!(
            "this image was made by an older alang (image format {found}, now {IMAGE_VERSION}), \
             before S1 changed the argument order of builtins and std; there is no automatic \
             migration"
        ),
    )
    .hint(REWRITE_HINT)
}

/// `store.needs_rewrite` for an image from before S1; `open_legacy` checks it after
/// `refuse_newer`, before anything reads the image.
pub(crate) fn refuse_rewrite(conn: &Connection) -> DbResult<()> {
    let found = user_version(conn)?;
    if found < REWRITE_BELOW && table_exists(conn, "groups")? {
        return Err(needs_rewrite(found));
    }
    Ok(())
}

pub(crate) fn needs_migration(found: i64) -> Diagnostic {
    Diagnostic::new(
        "store.needs_migration",
        format!(
            "this image was made by an older alang (image format {found}, now {IMAGE_VERSION}); \
             run `alang migrate OLD NEW` to copy it into a new file in the current format"
        ),
    )
    .hint(
        "the old file is left untouched; open the new one afterwards. The copy keeps its \
         libraries' versions (an image without std gains this alang's); `alang lib upgrade \
         --codebase NEW lib.std builtin` (try `--dry-run` first) brings std to this alang's \
         version",
    )
}

/// A stored source of `(kind, name)` that no longer parses. One that uses a word reserved
/// since it was stored (V7's `handle` and `effect`) is how an older image fails to migrate, so it
/// keeps the parser's code and says what to do; anything else is internal.
pub(crate) fn unparsable(kind: Kind, name: &str, ds: &[Diagnostic]) -> Diagnostic {
    match ds.iter().find(|d| d.code == "parse.reserved_word") {
        Some(d) => {
            let mut out = Diagnostic::new(
                "parse.reserved_word",
                format!(
                    "the stored {} `{name}` no longer parses: {}",
                    kind.as_str(),
                    d.message
                ),
            )
            .hint(OLDER_ALANG_HINT);
            out.path = d.path.clone();
            out
        }
        None => internal(format!("stored source does not parse: {ds:?}")),
    }
}

/// What to do about a word reserved since an old image stored it (`unparsable`, and `alang
/// migrate`'s import).
pub const OLDER_ALANG_HINT: &str = "it was stored by an older alang, before this word was \
     reserved: rename or update it with that alang so it no longer uses the word, then migrate \
     again";

/// Why a name gives `export.unprintable`: the start of both hints below.
macro_rules! unprintable_why {
    () => {
        "a name is printed in full at the root when its last segment, or one of its \
         operations', is a keyword, or when a name in its namespace hides a root name it uses; \
         there it can't use its namespace's `internal` names, and the names it uses may read \
         back as other names (the message shows what it would read back as)"
    };
}

/// What to do about `export.unprintable` from `export`.
pub const UNPRINTABLE_HINT: &str = concat!(
    unprintable_why!(),
    ". Rename it (or the operation, or the hiding name), or make the names it uses public, \
     then try again"
);

/// What to do about `export.unprintable` from `alang migrate`, whose image this alang can't
/// change.
pub const UNPRINTABLE_MIGRATE_HINT: &str = concat!(
    unprintable_why!(),
    ". Only the alang that made this image can change it: with that alang, rename the name \
     (or the operation, or the hiding name), or make the names it uses public, then migrate \
     again"
);

/// `alang migrate` refuses an image made by a newer alang, whose format it can't read.
pub(crate) fn refuse_newer(conn: &Connection) -> DbResult<()> {
    let found = user_version(conn)?;
    if found > IMAGE_VERSION {
        return Err(Diagnostic::new(
            "store.newer_image",
            format!(
                "this image was made by a newer alang (image format {found}; this alang reads \
                 formats up to {IMAGE_VERSION})"
            ),
        )
        .hint("open or migrate it with that alang or a later one"));
    }
    Ok(())
}

pub(crate) fn user_version(conn: &Connection) -> DbResult<i64> {
    conn.query_row("PRAGMA user_version", [], |r| r.get(0))
        .map_err(internal)
}

fn table_exists(conn: &Connection, name: &str) -> DbResult<bool> {
    conn.prepare("SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = ?1")
        .and_then(|mut s| s.exists(params![name]))
        .map_err(internal)
}

pub(crate) fn init(conn: &Connection) -> DbResult<()> {
    let found = user_version(conn)?;
    if found < IMAGE_VERSION && table_exists(conn, "groups")? {
        return Err(if found < REWRITE_BELOW {
            needs_rewrite(found)
        } else {
            needs_migration(found)
        });
    }
    conn.execute_batch(SCHEMA).map_err(internal)?;
    if !has_column(conn, "checks", "discarded")?
        || !has_column(conn, "checks", "evidence")?
        || !has_column(conn, "checks", "generator")?
        || !has_column(conn, "modular_proofs", "axioms")?
    {
        // An old image: migrate under a write lock, checking again inside it, so two processes
        // opening the same image at once cannot both add a column. All or nothing.
        conn.execute_batch("BEGIN IMMEDIATE").map_err(internal)?;
        let migrated = migrate_columns(conn);
        let end = if migrated.is_ok() {
            "COMMIT"
        } else {
            "ROLLBACK"
        };
        conn.execute_batch(end).map_err(internal)?;
        migrated?;
    }
    // Stamp a fresh image; a current one is not written on every open.
    if found < IMAGE_VERSION {
        conn.execute_batch(&format!("PRAGMA user_version = {IMAGE_VERSION}"))
            .map_err(internal)?;
    }
    Ok(())
}

/// Adds the columns that older images' `checks` and `modular_proofs` tables lack.
fn migrate_columns(conn: &Connection) -> DbResult<()> {
    // Images made before V1 have a `checks` table without `discarded`.
    if !has_column(conn, "checks", "discarded")? {
        conn.execute_batch("ALTER TABLE checks ADD COLUMN discarded INTEGER")
            .map_err(internal)?;
    }
    // Images made before V4 have a `checks` table without the evidence columns. Their passes
    // were sampled, except a single-trial pass, which was most likely an example (a property
    // without inputs); if not, the next full check re-runs it.
    if !has_column(conn, "checks", "evidence")? {
        conn.execute_batch(
            "ALTER TABLE checks ADD COLUMN evidence TEXT NOT NULL DEFAULT 'sampled';
             ALTER TABLE checks ADD COLUMN bound INTEGER;
             ALTER TABLE checks ADD COLUMN complete INTEGER NOT NULL DEFAULT 0;
             UPDATE checks SET evidence = 'example' WHERE status = 'passed' AND trials = 1;",
        )
        .map_err(internal)?;
    }
    // Images made before N5a have no `generator` column. Their rows read as sampler version 0,
    // so their sampled passes re-run under the current sampler.
    if !has_column(conn, "checks", "generator")? {
        conn.execute_batch("ALTER TABLE checks ADD COLUMN generator INTEGER NOT NULL DEFAULT 0")
            .map_err(internal)?;
    }
    // Images made before V5.1 have no `axioms` on their modular proofs: those rows read as ''
    // and are valid only for their exact query, as before.
    if !has_column(conn, "modular_proofs", "axioms")? {
        conn.execute_batch("ALTER TABLE modular_proofs ADD COLUMN axioms TEXT NOT NULL DEFAULT ''")
            .map_err(internal)?;
    }
    Ok(())
}

/// Whether `table` has a column named `column`.
fn has_column(conn: &Connection, table: &str, column: &str) -> DbResult<bool> {
    conn.prepare("SELECT 1 FROM pragma_table_info(?1) WHERE name = ?2")
        .and_then(|mut s| s.exists(params![table, column]))
        .map_err(internal)
}

pub(crate) fn hash_of(bytes: Vec<u8>) -> DbResult<Hash> {
    let arr: [u8; 32] = bytes
        .try_into()
        .map_err(|_| internal("a hash column is not 32 bytes"))?;
    Ok(Hash(arr))
}

fn opt_ref(h: Option<Vec<u8>>, i: Option<u32>) -> DbResult<Option<MemberRef>> {
    match (h, i) {
        (Some(h), Some(i)) => Ok(Some(MemberRef {
            hash: hash_of(h)?,
            idx: i,
        })),
        (None, None) => Ok(None),
        _ => Err(internal(
            "a log row has a hash without an index, or the reverse",
        )),
    }
}

fn refs(conn: &Connection, sql: &str, p: impl rusqlite::Params) -> DbResult<Vec<MemberRef>> {
    let mut stmt = conn.prepare(sql).map_err(internal)?;
    let rows = stmt
        .query_map(p, |r| Ok((r.get::<_, Vec<u8>>(0)?, r.get::<_, u32>(1)?)))
        .map_err(internal)?;
    let mut out = Vec::new();
    for row in rows {
        let (h, i) = row.map_err(internal)?;
        out.push(MemberRef {
            hash: hash_of(h)?,
            idx: i,
        });
    }
    Ok(out)
}

pub(crate) fn named(
    conn: &Connection,
    sql: &str,
    p: impl rusqlite::Params,
) -> DbResult<Vec<(String, MemberRef)>> {
    let mut stmt = conn.prepare(sql).map_err(internal)?;
    let rows = stmt
        .query_map(p, |r| {
            Ok((
                r.get::<_, String>(0)?,
                r.get::<_, Vec<u8>>(1)?,
                r.get::<_, u32>(2)?,
            ))
        })
        .map_err(internal)?;
    let mut out = Vec::new();
    for row in rows {
        let (n, h, i) = row.map_err(internal)?;
        out.push((
            n,
            MemberRef {
                hash: hash_of(h)?,
                idx: i,
            },
        ));
    }
    Ok(out)
}

pub(crate) fn get_name(conn: &Connection, kind: Kind, name: &str) -> DbResult<Option<MemberRef>> {
    let row = conn
        .query_row(
            "SELECT hash, idx FROM names WHERE kind = ?1 AND name = ?2",
            params![kind.as_str(), name],
            |r| Ok((r.get::<_, Vec<u8>>(0)?, r.get::<_, u32>(1)?)),
        )
        .optional()
        .map_err(internal)?;
    row.map(|(h, i)| {
        Ok(MemberRef {
            hash: hash_of(h)?,
            idx: i,
        })
    })
    .transpose()
}

/// Points `name` at `target` (or removes it), logging the change.
pub(crate) fn set_name(
    conn: &Connection,
    kind: Kind,
    name: &str,
    target: Option<(MemberRef, &str)>,
    cause: &str,
) -> DbResult<()> {
    let old = get_name(conn, kind, name)?;
    match target {
        Some(t) => conn.execute(
            "INSERT INTO names (kind, name, hash, idx, source) VALUES (?1, ?2, ?3, ?4, ?5)
             ON CONFLICT(kind, name) DO UPDATE SET hash = excluded.hash, idx = excluded.idx, source = excluded.source",
            params![kind.as_str(), name, &t.0.hash.0[..], t.0.idx, t.1],
        ),
        None => conn.execute(
            "DELETE FROM names WHERE kind = ?1 AND name = ?2",
            params![kind.as_str(), name],
        ),
    }
    .map_err(internal)?;
    conn.execute(
        "INSERT INTO name_log (kind, name, old_hash, old_idx, new_hash, new_idx, cause) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)",
        params![
            kind.as_str(),
            name,
            old.map(|m| m.hash.0.to_vec()),
            old.map(|m| m.idx),
            target.map(|(m, _)| m.hash.0.to_vec()),
            target.map(|(m, _)| m.idx),
            cause
        ],
    )
    .map_err(internal)?;
    Ok(())
}

/// The canonical source of the form bound under `name`.
pub(crate) fn name_source(conn: &Connection, kind: Kind, name: &str) -> DbResult<Option<String>> {
    conn.query_row(
        "SELECT source FROM names WHERE kind = ?1 AND name = ?2",
        params![kind.as_str(), name],
        |r| r.get(0),
    )
    .optional()
    .map_err(internal)
}

/// Rewrites a binding's source without re-pointing it (no log row).
pub(crate) fn set_name_source(
    conn: &Connection,
    kind: Kind,
    name: &str,
    source: &str,
) -> DbResult<()> {
    let n = conn
        .execute(
            "UPDATE names SET source = ?3 WHERE kind = ?1 AND name = ?2",
            params![kind.as_str(), name, source],
        )
        .map_err(internal)?;
    if n == 0 {
        return Err(internal(format!(
            "no {} named `{name}` to rewrite",
            kind.as_str()
        )));
    }
    Ok(())
}

pub(crate) fn names(conn: &Connection, kind: Kind) -> DbResult<Vec<(String, MemberRef)>> {
    named(
        conn,
        "SELECT name, hash, idx FROM names WHERE kind = ?1 ORDER BY name",
        params![kind.as_str()],
    )
}

/// Current names of `kind` that point into group `hash`.
pub(crate) fn names_pointing_to(
    conn: &Connection,
    kind: Kind,
    hash: &Hash,
) -> DbResult<Vec<(String, MemberRef)>> {
    named(
        conn,
        "SELECT name, hash, idx FROM names WHERE kind = ?1 AND hash = ?2 ORDER BY name",
        params![kind.as_str(), &hash.0[..]],
    )
}

pub(crate) fn insert_group(
    conn: &Connection,
    kind: Kind,
    hash: &Hash,
    bytes: &[u8],
) -> DbResult<()> {
    conn.execute(
        "INSERT OR IGNORE INTO groups (hash, kind, bytes) VALUES (?1, ?2, ?3)",
        params![&hash.0[..], kind.as_str(), bytes],
    )
    .map_err(internal)?;
    Ok(())
}

pub(crate) fn group(conn: &Connection, hash: &Hash) -> DbResult<Option<(Kind, Vec<u8>)>> {
    let row = conn
        .query_row(
            "SELECT kind, bytes FROM groups WHERE hash = ?1",
            params![&hash.0[..]],
            |r| Ok((r.get::<_, String>(0)?, r.get::<_, Vec<u8>>(1)?)),
        )
        .optional()
        .map_err(internal)?;
    row.map(|(k, b)| Ok((Kind::parse(&k)?, b))).transpose()
}

pub(crate) fn insert_member(conn: &Connection, m: MemberRef, row: &MemberRow) -> DbResult<()> {
    conn.execute(
        "INSERT OR IGNORE INTO members (hash, idx, kind, display_name, source, first_order) VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
        params![&m.hash.0[..], m.idx, row.kind.as_str(), row.display_name, row.source, row.first_order],
    )
    .map_err(internal)?;
    Ok(())
}

pub(crate) fn member(conn: &Connection, m: MemberRef) -> DbResult<Option<MemberRow>> {
    let row = conn
        .query_row(
            "SELECT kind, display_name, source, first_order FROM members WHERE hash = ?1 AND idx = ?2",
            params![&m.hash.0[..], m.idx],
            |r| Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?, r.get::<_, String>(2)?, r.get::<_, bool>(3)?)),
        )
        .optional()
        .map_err(internal)?;
    row.map(|(k, display_name, source, first_order)| {
        Ok(MemberRow {
            kind: Kind::parse(&k)?,
            display_name,
            source,
            first_order,
        })
    })
    .transpose()
}

/// The stored member hashes just below and just above `h`, in order (at most 2, neither `h`).
pub(crate) fn hash_neighbours(conn: &Connection, h: &Hash) -> DbResult<Vec<Hash>> {
    let mut out = Vec::new();
    for sql in [
        "SELECT hash FROM members WHERE hash < ?1 ORDER BY hash DESC LIMIT 1",
        "SELECT hash FROM members WHERE hash > ?1 ORDER BY hash ASC LIMIT 1",
    ] {
        let row: Option<Vec<u8>> = conn
            .query_row(sql, params![&h.0[..]], |r| r.get(0))
            .optional()
            .map_err(internal)?;
        if let Some(b) = row {
            out.push(hash_of(b)?);
        }
    }
    Ok(out)
}

/// The distinct stored member hashes whose hex starts with `prefix` (1 to 64 lowercase hex
/// digits), in order, at most `limit`.
pub(crate) fn hashes_with_prefix(
    conn: &Connection,
    prefix: &str,
    limit: usize,
) -> DbResult<Vec<Hash>> {
    let bound = |fill: char| {
        let rest: String = std::iter::repeat_n(fill, 64 - prefix.len().min(64)).collect();
        Hash::from_hex(&format!("{prefix}{rest}"))
            .ok_or_else(|| internal(format!("`{prefix}` is not a hex hash prefix")))
    };
    let (lo, hi) = (bound('0')?, bound('f')?);
    let mut stmt = conn
        .prepare(
            "SELECT DISTINCT hash FROM members WHERE hash BETWEEN ?1 AND ?2 ORDER BY hash LIMIT ?3",
        )
        .map_err(internal)?;
    let rows = stmt
        .query_map(params![&lo.0[..], &hi.0[..], limit as i64], |r| {
            r.get::<_, Vec<u8>>(0)
        })
        .map_err(internal)?;
    rows.map(|r| hash_of(r.map_err(internal)?)).collect()
}

/// Every member first stored under `display_name`, with its kind.
pub(crate) fn members_named(
    conn: &Connection,
    display_name: &str,
) -> DbResult<Vec<(Kind, MemberRef)>> {
    let mut stmt = conn
        .prepare("SELECT kind, hash, idx FROM members WHERE display_name = ?1 ORDER BY hash, idx")
        .map_err(internal)?;
    let rows = stmt
        .query_map(params![display_name], |r| {
            Ok((
                r.get::<_, String>(0)?,
                r.get::<_, Vec<u8>>(1)?,
                r.get::<_, u32>(2)?,
            ))
        })
        .map_err(internal)?;
    let mut out = Vec::new();
    for row in rows {
        let (k, h, i) = row.map_err(internal)?;
        out.push((
            Kind::parse(&k)?,
            MemberRef {
                hash: hash_of(h)?,
                idx: i,
            },
        ));
    }
    Ok(out)
}

pub(crate) fn insert_dep(conn: &Connection, from: MemberRef, to: MemberRef) -> DbResult<()> {
    conn.execute(
        "INSERT OR IGNORE INTO deps (from_hash, from_idx, to_hash, to_idx) VALUES (?1, ?2, ?3, ?4)",
        params![&from.hash.0[..], from.idx, &to.hash.0[..], to.idx],
    )
    .map_err(internal)?;
    Ok(())
}

/// `to` and every member that reaches it through `deps`, transitively (one recursive query over
/// the `deps_to` index; `UNION` stops at cycles). Unordered.
pub(crate) fn reaching(conn: &Connection, to: MemberRef) -> DbResult<Vec<MemberRef>> {
    let mut stmt = conn
        .prepare_cached(
            "WITH RECURSIVE up(h, i) AS (
                 SELECT ?1, ?2
                 UNION
                 SELECT d.from_hash, d.from_idx FROM deps d JOIN up ON d.to_hash = up.h AND d.to_idx = up.i
             )
             SELECT h, i FROM up",
        )
        .map_err(internal)?;
    let rows = stmt
        .query_map(params![&to.hash.0[..], to.idx], |r| {
            Ok((r.get::<_, Vec<u8>>(0)?, r.get::<_, u32>(1)?))
        })
        .map_err(internal)?;
    let mut out = Vec::new();
    for row in rows {
        let (h, i) = row.map_err(internal)?;
        out.push(MemberRef {
            hash: hash_of(h)?,
            idx: i,
        });
    }
    Ok(out)
}

pub(crate) fn dependents(conn: &Connection, to: MemberRef) -> DbResult<Vec<MemberRef>> {
    refs(
        conn,
        "SELECT from_hash, from_idx FROM deps WHERE to_hash = ?1 AND to_idx = ?2 ORDER BY from_hash, from_idx",
        params![&to.hash.0[..], to.idx],
    )
}

pub(crate) fn dependencies(conn: &Connection, from: MemberRef) -> DbResult<Vec<MemberRef>> {
    refs(
        conn,
        "SELECT to_hash, to_idx FROM deps WHERE from_hash = ?1 AND from_idx = ?2 ORDER BY to_hash, to_idx",
        params![&from.hash.0[..], from.idx],
    )
}

/// What the members of group `hash` refer to, together: their own group included, when its
/// members refer to each other.
pub(crate) fn group_dependencies(conn: &Connection, hash: &Hash) -> DbResult<Vec<MemberRef>> {
    refs(
        conn,
        "SELECT DISTINCT to_hash, to_idx FROM deps WHERE from_hash = ?1 ORDER BY to_hash, to_idx",
        params![&hash.0[..]],
    )
}

pub(crate) fn set_todo(conn: &Connection, kind: Kind, name: &str, reason: &str) -> DbResult<()> {
    conn.execute(
        "INSERT INTO todo (kind, name, reason) VALUES (?1, ?2, ?3)
         ON CONFLICT(kind, name) DO UPDATE SET reason = excluded.reason",
        params![kind.as_str(), name, reason],
    )
    .map_err(internal)?;
    Ok(())
}

pub(crate) fn clear_todo(conn: &Connection, kind: Kind, name: &str) -> DbResult<()> {
    conn.execute(
        "DELETE FROM todo WHERE kind = ?1 AND name = ?2",
        params![kind.as_str(), name],
    )
    .map_err(internal)?;
    Ok(())
}

/// Deletes every note on `(kind, name)` and its id counter.
pub(crate) fn delete_notes(conn: &Connection, kind: Kind, name: &str) -> DbResult<()> {
    for table in ["notes", "note_seq"] {
        conn.execute(
            &format!("DELETE FROM {table} WHERE kind = ?1 AND name = ?2"),
            params![kind.as_str(), name],
        )
        .map_err(internal)?;
    }
    Ok(())
}

/// The reason of `name`'s todo entry, if it has one.
pub(crate) fn todo_entry_reason(
    conn: &Connection,
    kind: Kind,
    name: &str,
) -> DbResult<Option<String>> {
    conn.query_row(
        "SELECT reason FROM todo WHERE kind = ?1 AND name = ?2",
        params![kind.as_str(), name],
        |r| r.get::<_, String>(0),
    )
    .optional()
    .map_err(internal)
}

pub(crate) fn in_todo(conn: &Connection, kind: Kind, name: &str) -> DbResult<bool> {
    conn.query_row(
        "SELECT EXISTS (SELECT 1 FROM todo WHERE kind = ?1 AND name = ?2)",
        params![kind.as_str(), name],
        |r| r.get::<_, bool>(0),
    )
    .map_err(internal)
}

pub(crate) fn rename_todo(conn: &Connection, kind: Kind, old: &str, new: &str) -> DbResult<()> {
    conn.execute(
        "UPDATE todo SET name = ?3 WHERE kind = ?1 AND name = ?2",
        params![kind.as_str(), old, new],
    )
    .map_err(internal)?;
    Ok(())
}

pub(crate) fn todos(conn: &Connection) -> DbResult<Vec<(Kind, String, String)>> {
    let mut stmt = conn
        .prepare("SELECT kind, name, reason FROM todo ORDER BY kind, name")
        .map_err(internal)?;
    let rows = stmt
        .query_map([], |r| {
            Ok((
                r.get::<_, String>(0)?,
                r.get::<_, String>(1)?,
                r.get::<_, String>(2)?,
            ))
        })
        .map_err(internal)?;
    let mut out = Vec::new();
    for row in rows {
        let (k, n, r) = row.map_err(internal)?;
        out.push((Kind::parse(&k)?, n, r));
    }
    Ok(out)
}

pub(crate) fn log(conn: &Connection, name: &str) -> DbResult<Vec<LogEntry>> {
    let mut stmt = conn
        .prepare("SELECT kind, name, old_hash, old_idx, new_hash, new_idx, cause FROM name_log WHERE name = ?1 ORDER BY seq")
        .map_err(internal)?;
    let rows = stmt
        .query_map(params![name], |r| {
            Ok((
                r.get::<_, String>(0)?,
                r.get::<_, String>(1)?,
                r.get::<_, Option<Vec<u8>>>(2)?,
                r.get::<_, Option<u32>>(3)?,
                r.get::<_, Option<Vec<u8>>>(4)?,
                r.get::<_, Option<u32>>(5)?,
                r.get::<_, String>(6)?,
            ))
        })
        .map_err(internal)?;
    let mut out = Vec::new();
    for row in rows {
        let (k, name, oh, oi, nh, ni, cause) = row.map_err(internal)?;
        out.push(LogEntry {
            kind: Kind::parse(&k)?,
            name,
            old: opt_ref(oh, oi)?,
            new: opt_ref(nh, ni)?,
            cause,
        });
    }
    Ok(out)
}

/// How an implementation is keyed in `checks`: an empty hash for none.
pub(crate) fn impl_key(implementation: Option<MemberRef>) -> (Vec<u8>, u32) {
    match implementation {
        Some(m) => (m.hash.0.to_vec(), m.idx),
        None => (Vec::new(), 0),
    }
}

/// The inverse of [`impl_key`]: the implementation in columns `at` (hash) and `at + 1` (idx).
pub(crate) fn impl_of(r: &Row, at: usize) -> rusqlite::Result<Option<MemberRef>> {
    if r.get::<_, Vec<u8>>(at)?.is_empty() {
        return Ok(None);
    }
    member_at(r, at).map(Some)
}

/// The member in columns `at` (hash) and `at + 1` (idx).
pub(crate) fn member_at(r: &Row, at: usize) -> rusqlite::Result<MemberRef> {
    Ok(MemberRef {
        hash: Hash(r.get(at)?),
        idx: r.get(at + 1)?,
    })
}

/// What a `checks` row's `complete` column holds for a complete exhaustive pass: the evidence
/// version that wrote it. Any other non-zero value is a claim an older alang made and is read
/// as `false` (bounded), so the next exhaustive check re-runs it. Bump it whenever what
/// `complete` may claim narrows; old claims then stop counting without an image bump.
///
/// 1: before the 2026-11-28 review (R1), when a pass over `Float` or `Char` inputs, of which
/// only edge cases are enumerated, was marked complete. 2: only finite domains are complete.
pub(crate) const COMPLETE_VERSION: i64 = 2;

/// The `checks` columns after the key, in the order [`check_at`] reads them.
pub(crate) const CHECK_FIELDS: &str =
    "status, trials, seed, counterexample, fault, discarded, evidence, bound, complete, generator";

/// A `checks` row for `(prop, implementation)` whose [`CHECK_FIELDS`] start at column `at`.
pub(crate) fn check_at(
    r: &Row,
    at: usize,
    prop: MemberRef,
    implementation: Option<MemberRef>,
) -> rusqlite::Result<CheckRecord> {
    Ok(CheckRecord {
        prop,
        implementation,
        status: r.get(at)?,
        trials: r.get(at + 1)?,
        seed: r.get::<_, i64>(at + 2)? as u64,
        counterexample: r.get(at + 3)?,
        fault: r.get(at + 4)?,
        discarded: r.get(at + 5)?,
        evidence: r.get(at + 6)?,
        bound: r.get(at + 7)?,
        complete: r.get::<_, i64>(at + 8)? == COMPLETE_VERSION,
        generator: r.get(at + 9)?,
    })
}

pub(crate) fn get_check(
    conn: &Connection,
    prop: MemberRef,
    implementation: Option<MemberRef>,
) -> DbResult<Option<CheckRecord>> {
    let (ih, ii) = impl_key(implementation);
    conn.query_row(
        &format!(
            "SELECT {CHECK_FIELDS} FROM checks
             WHERE prop_hash = ?1 AND prop_idx = ?2 AND impl_hash = ?3 AND impl_idx = ?4"
        ),
        params![&prop.hash.0[..], prop.idx, ih, ii],
        |r| check_at(r, 0, prop, implementation),
    )
    .optional()
    .map_err(internal)
}

pub(crate) fn put_check(conn: &Connection, r: &CheckRecord) -> DbResult<()> {
    let (ih, ii) = impl_key(r.implementation);
    conn.execute(
        "INSERT OR REPLACE INTO checks
         (prop_hash, prop_idx, impl_hash, impl_idx, status, trials, seed, counterexample, fault,
          discarded, evidence, bound, complete, generator)
         VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13, ?14)",
        params![
            &r.prop.hash.0[..],
            r.prop.idx,
            ih,
            ii,
            r.status,
            r.trials,
            r.seed as i64,
            r.counterexample,
            r.fault,
            r.discarded,
            r.evidence,
            r.bound,
            if r.complete { COMPLETE_VERSION } else { 0 },
            r.generator
        ],
    )
    .map_err(internal)?;
    Ok(())
}

/// The counterexamples remembered for `prop`, oldest first.
pub(crate) fn counterexamples(conn: &Connection, prop: MemberRef) -> DbResult<Vec<String>> {
    let mut stmt = conn
        .prepare(
            "SELECT args FROM counterexamples WHERE prop_hash = ?1 AND prop_idx = ?2 ORDER BY rowid",
        )
        .map_err(internal)?;
    let rows = stmt
        .query_map(params![&prop.hash.0[..], prop.idx], |r| {
            r.get::<_, String>(0)
        })
        .map_err(internal)?;
    rows.map(|r| r.map_err(internal)).collect()
}

pub(crate) fn add_counterexample(conn: &Connection, prop: MemberRef, args: &str) -> DbResult<()> {
    conn.execute(
        "INSERT OR IGNORE INTO counterexamples (prop_hash, prop_idx, args) VALUES (?1, ?2, ?3)",
        params![&prop.hash.0[..], prop.idx, args],
    )
    .map_err(internal)?;
    Ok(())
}

/// The key of an adequacy result for the properties `members` (a spec's, or one law alone):
/// their members sorted, each as its group hash then its index in little-endian, hashed.
/// Cached rows are keyed by it, so these bytes never change.
pub fn spec_key(members: &[MemberRef]) -> Hash {
    let mut ms = members.to_vec();
    ms.sort();
    let mut bytes = Vec::new();
    for m in ms {
        bytes.extend_from_slice(&m.hash.0);
        bytes.extend_from_slice(&m.idx.to_le_bytes());
    }
    Hash::of(&bytes)
}

/// The cached adequacy result for `(spec_key, subject)` under `config`: its trials and JSON.
pub(crate) fn get_adequacy(
    conn: &Connection,
    spec_key: Hash,
    subject: MemberRef,
    config: &str,
) -> DbResult<Option<(u32, String)>> {
    conn.query_row(
        "SELECT trials, result FROM adequacy
         WHERE spec_key = ?1 AND impl_hash = ?2 AND impl_idx = ?3 AND config = ?4",
        params![&spec_key.0[..], &subject.hash.0[..], subject.idx, config],
        |r| Ok((r.get(0)?, r.get(1)?)),
    )
    .optional()
    .map_err(internal)
}

/// Caches an adequacy result, replacing any under the same `(spec_key, subject, config)`.
pub(crate) fn put_adequacy(
    conn: &Connection,
    spec_key: Hash,
    subject: MemberRef,
    config: &str,
    trials: u32,
    result: &str,
) -> DbResult<()> {
    conn.execute(
        "INSERT OR REPLACE INTO adequacy (spec_key, impl_hash, impl_idx, config, trials, result)
         VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
        params![
            &spec_key.0[..],
            &subject.hash.0[..],
            subject.idx,
            config,
            trials,
            result
        ],
    )
    .map_err(internal)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn conn() -> Connection {
        let c = Connection::open_in_memory().unwrap();
        init(&c).unwrap();
        c
    }

    fn m(b: u8, idx: u32) -> MemberRef {
        MemberRef {
            hash: Hash([b; 32]),
            idx,
        }
    }

    /// A hash whose hex starts with `prefix`, the rest `fill`.
    fn hx(prefix: &str, fill: char) -> Hash {
        let rest: String = std::iter::repeat_n(fill, 64 - prefix.len()).collect();
        Hash::from_hex(&format!("{prefix}{rest}")).unwrap()
    }

    fn put(c: &Connection, h: Hash, idx: u32) {
        let row = MemberRow {
            kind: Kind::Term,
            display_name: "f".into(),
            source: "(def f 1)".into(),
            first_order: false,
        };
        insert_member(c, MemberRef { hash: h, idx }, &row).unwrap();
    }

    #[test]
    fn hash_prefixes_find_members_and_neighbours() {
        let c = conn();
        let (a, b, z) = (hx("abcdef0123", '0'), hx("abcdef0124", '0'), hx("ff", '1'));
        for h in [a, b, z] {
            put(&c, h, 0);
        }
        put(&c, a, 1);
        assert_eq!(hashes_with_prefix(&c, "abcdef01", 11).unwrap(), vec![a, b]);
        assert_eq!(hashes_with_prefix(&c, "abcdef01", 1).unwrap(), vec![a]);
        assert_eq!(hashes_with_prefix(&c, "abcdef012", 11).unwrap(), vec![a, b]);
        assert_eq!(hashes_with_prefix(&c, "abcdef0124", 11).unwrap(), vec![b]);
        assert_eq!(hashes_with_prefix(&c, "abcdef02", 11).unwrap(), vec![]);
        assert_eq!(hashes_with_prefix(&c, &z.to_string(), 11).unwrap(), vec![z]);
        assert_eq!(hash_neighbours(&c, &a).unwrap(), vec![b]);
        assert_eq!(hash_neighbours(&c, &b).unwrap(), vec![a, z]);
        assert_eq!(hash_neighbours(&c, &z).unwrap(), vec![b]);
    }

    #[test]
    fn names_are_set_moved_deleted_and_logged() {
        let c = conn();
        assert_eq!(get_name(&c, Kind::Term, "f").unwrap(), None);
        set_name(&c, Kind::Term, "f", Some((m(1, 0), "(def f 1)")), "define").unwrap();
        set_name(&c, Kind::Term, "f", Some((m(2, 1), "(def f 2)")), "update").unwrap();
        assert_eq!(get_name(&c, Kind::Term, "f").unwrap(), Some(m(2, 1)));
        assert_eq!(
            get_name(&c, Kind::Data, "f").unwrap(),
            None,
            "namespaces are separate"
        );
        set_name(&c, Kind::Term, "f", None, "rename to g").unwrap();
        assert_eq!(get_name(&c, Kind::Term, "f").unwrap(), None);
        let log = log(&c, "f").unwrap();
        assert_eq!(log.len(), 3);
        assert_eq!(
            (log[1].old, log[1].new, log[1].cause.as_str()),
            (Some(m(1, 0)), Some(m(2, 1)), "update")
        );
        assert_eq!((log[2].old, log[2].new), (Some(m(2, 1)), None));
    }

    #[test]
    fn members_groups_deps_and_todos() {
        let c = conn();
        insert_group(&c, Kind::Term, &Hash([1; 32]), b"bytes").unwrap();
        assert_eq!(
            group(&c, &Hash([1; 32])).unwrap(),
            Some((Kind::Term, b"bytes".to_vec()))
        );
        let row = MemberRow {
            kind: Kind::Term,
            display_name: "f".into(),
            source: "(def f 1)".into(),
            first_order: false,
        };
        insert_member(&c, m(1, 0), &row).unwrap();
        assert_eq!(member(&c, m(1, 0)).unwrap(), Some(row));
        insert_dep(&c, m(1, 0), m(2, 0)).unwrap();
        insert_dep(&c, m(1, 0), m(2, 0)).unwrap();
        assert_eq!(dependencies(&c, m(1, 0)).unwrap(), vec![m(2, 0)]);
        assert_eq!(dependents(&c, m(2, 0)).unwrap(), vec![m(1, 0)]);
        set_todo(&c, Kind::Term, "f", "broken").unwrap();
        rename_todo(&c, Kind::Term, "f", "g").unwrap();
        assert_eq!(
            todos(&c).unwrap(),
            vec![(Kind::Term, "g".to_string(), "broken".to_string())]
        );
        clear_todo(&c, Kind::Term, "g").unwrap();
        assert!(todos(&c).unwrap().is_empty());
        set_name(&c, Kind::Term, "b", Some((m(1, 1), "(def b 1)")), "define").unwrap();
        set_name(&c, Kind::Term, "a", Some((m(1, 0), "(def a 1)")), "define").unwrap();
        set_name(&c, Kind::Term, "z", Some((m(3, 0), "(def z 1)")), "define").unwrap();
        let in_group: Vec<String> = names_pointing_to(&c, Kind::Term, &Hash([1; 32]))
            .unwrap()
            .into_iter()
            .map(|(n, _)| n)
            .collect();
        assert_eq!(in_group, ["a", "b"]);
        assert_eq!(names(&c, Kind::Term).unwrap().len(), 3);
    }

    #[test]
    fn aliases_keep_their_own_source() {
        let c = conn();
        set_name(&c, Kind::Term, "f", Some((m(1, 0), "(def f 1)")), "define").unwrap();
        set_name(&c, Kind::Term, "g", Some((m(1, 0), "(def g 1)")), "define").unwrap();
        assert_eq!(
            name_source(&c, Kind::Term, "f").unwrap().as_deref(),
            Some("(def f 1)")
        );
        assert_eq!(
            name_source(&c, Kind::Term, "g").unwrap().as_deref(),
            Some("(def g 1)")
        );
        set_name_source(&c, Kind::Term, "f", "(def k 1)").unwrap();
        assert_eq!(
            name_source(&c, Kind::Term, "f").unwrap().as_deref(),
            Some("(def k 1)")
        );
        assert_eq!(
            name_source(&c, Kind::Term, "g").unwrap().as_deref(),
            Some("(def g 1)")
        );
        assert_eq!(get_name(&c, Kind::Term, "f").unwrap(), Some(m(1, 0)));
        assert_eq!(
            log(&c, "f").unwrap().len(),
            1,
            "no log row for a source rewrite"
        );
        assert!(set_name_source(&c, Kind::Term, "nope", "x").is_err());
        assert_eq!(name_source(&c, Kind::Term, "nope").unwrap(), None);
    }

    #[test]
    fn kinds_round_trip() {
        for k in Kind::ALL {
            assert_eq!(Kind::parse(k.as_str()).unwrap(), k);
        }
        assert!(Kind::Spec.is_prop() && Kind::Law.is_prop());
        assert!(!Kind::Term.is_prop() && !Kind::Data.is_prop());
        assert!(Kind::Assumption.is_lockable() && !Kind::Assumption.is_prop());
        assert!(Kind::Spec.is_lockable() && Kind::Law.is_lockable() && !Kind::Term.is_lockable());
    }

    #[test]
    fn check_records_and_counterexamples() {
        let c = conn();
        let law = CheckRecord {
            prop: m(1, 0),
            implementation: None,
            status: "passed".into(),
            trials: 100,
            seed: u64::MAX,
            counterexample: None,
            fault: None,
            discarded: None,
            evidence: "sampled".into(),
            bound: None,
            complete: false,
            generator: 0,
        };
        put_check(&c, &law).unwrap();
        assert_eq!(get_check(&c, m(1, 0), None).unwrap(), Some(law.clone()));
        let spec = CheckRecord {
            prop: m(1, 0),
            implementation: Some(m(2, 3)),
            status: "failed".into(),
            trials: 7,
            seed: 42,
            counterexample: Some("[\"(Nil)\"]".into()),
            fault: Some("eval.panic: no".into()),
            discarded: None,
            evidence: "sampled".into(),
            bound: None,
            complete: false,
            generator: 0,
        };
        put_check(&c, &spec).unwrap();
        assert_eq!(get_check(&c, m(1, 0), Some(m(2, 3))).unwrap(), Some(spec));
        assert_eq!(get_check(&c, m(1, 0), None).unwrap(), Some(law));
        assert_eq!(get_check(&c, m(9, 0), None).unwrap(), None);
        add_counterexample(&c, m(1, 0), "[1]").unwrap();
        add_counterexample(&c, m(1, 0), "[2]").unwrap();
        add_counterexample(&c, m(1, 0), "[1]").unwrap();
        assert_eq!(counterexamples(&c, m(1, 0)).unwrap(), vec!["[1]", "[2]"]);
    }

    #[test]
    fn only_current_complete_claims_are_read_back() {
        let c = conn();
        let full = CheckRecord {
            prop: m(1, 0),
            implementation: None,
            status: "passed".into(),
            trials: 4,
            seed: 0,
            counterexample: None,
            fault: None,
            discarded: None,
            evidence: "exhaustive".into(),
            bound: Some(0),
            complete: true,
            generator: 0,
        };
        put_check(&c, &full).unwrap();
        assert_eq!(get_check(&c, m(1, 0), None).unwrap(), Some(full.clone()));
        // A row an alang before evidence version 2 marked complete (`1`) may have covered only
        // part of a float or char domain: it reads back as bounded.
        c.execute("UPDATE checks SET complete = 1", []).unwrap();
        assert_eq!(
            get_check(&c, m(1, 0), None).unwrap(),
            Some(CheckRecord {
                complete: false,
                ..full
            })
        );
    }

    /// A format-6 image made before N5a has every `checks` column but `generator`: opening it adds
    /// the column, and its rows read as made by sampler version 0, so a sampled pass re-runs.
    #[test]
    fn an_image_without_the_generator_column_gets_it() {
        let c = Connection::open_in_memory().unwrap();
        c.execute_batch(
            "CREATE TABLE groups (hash BLOB PRIMARY KEY, kind TEXT NOT NULL, bytes BLOB NOT NULL);
             CREATE TABLE checks (
               prop_hash BLOB NOT NULL, prop_idx INTEGER NOT NULL, impl_hash BLOB NOT NULL, impl_idx INTEGER NOT NULL,
               status TEXT NOT NULL, trials INTEGER NOT NULL, seed INTEGER NOT NULL, counterexample TEXT, fault TEXT, discarded INTEGER,
               evidence TEXT NOT NULL DEFAULT 'sampled', bound INTEGER, complete INTEGER NOT NULL DEFAULT 0,
               PRIMARY KEY (prop_hash, prop_idx, impl_hash, impl_idx));",
        )
        .unwrap();
        c.execute(
            "INSERT INTO checks VALUES (?1, 0, X'', 0, 'passed', 100, 5, NULL, NULL, NULL, 'sampled', NULL, 0)",
            params![&m(1, 0).hash.0[..]],
        )
        .unwrap();
        // An image of the current format (6 on main 3750549): the column comes without a
        // format bump or migration.
        c.execute_batch(&format!("PRAGMA user_version = {IMAGE_VERSION}"))
            .unwrap();
        assert!(!has_column(&c, "checks", "generator").unwrap());
        init(&c).unwrap();
        assert_eq!(user_version(&c).unwrap(), IMAGE_VERSION);
        assert!(has_column(&c, "checks", "generator").unwrap());
        let r = get_check(&c, m(1, 0), None).unwrap().unwrap();
        assert_eq!(
            (r.evidence.as_str(), r.trials, r.generator),
            ("sampled", 100, 0)
        );
        // Opening again changes nothing.
        init(&c).unwrap();
        assert_eq!(get_check(&c, m(1, 0), None).unwrap(), Some(r));
    }

    /// An image made before V5.1 has no `axioms` on its modular proofs: opening it adds the
    /// column without a format bump, and its rows read as '' (valid for their exact query only).
    #[test]
    fn an_image_without_the_axioms_column_gets_it() {
        let c = Connection::open_in_memory().unwrap();
        c.execute_batch(
            "CREATE TABLE groups (hash BLOB PRIMARY KEY, kind TEXT NOT NULL, bytes BLOB NOT NULL);
             CREATE TABLE modular_proofs (
               key BLOB PRIMARY KEY, prop_name TEXT NOT NULL, method TEXT NOT NULL, solver TEXT NOT NULL,
               encoding INTEGER NOT NULL, assumptions TEXT NOT NULL, callees TEXT NOT NULL);",
        )
        .unwrap();
        let key = Hash([3; 32]);
        c.execute(
            "INSERT INTO modular_proofs VALUES (?1, 'rev/len', 'smt', 'z3 1', 1, '[]', '[\"append\"]')",
            params![&key.0[..]],
        )
        .unwrap();
        c.execute_batch(&format!("PRAGMA user_version = {IMAGE_VERSION}"))
            .unwrap();
        assert!(!has_column(&c, "modular_proofs", "axioms").unwrap());
        init(&c).unwrap();
        assert_eq!(user_version(&c).unwrap(), IMAGE_VERSION);
        assert!(has_column(&c, "modular_proofs", "axioms").unwrap());
        let r = crate::modular::get_modular(&c, key).unwrap().unwrap();
        assert_eq!(
            (r.prop_name.as_str(), r.callees.as_str(), r.axioms.as_str()),
            ("rev/len", "[\"append\"]", "")
        );
        // Opening again changes nothing.
        init(&c).unwrap();
        assert_eq!(crate::modular::get_modular(&c, key).unwrap(), Some(r));
    }
}
