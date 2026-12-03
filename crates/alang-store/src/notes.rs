//! Notes: documentation attached to current names, hidden from readers until they ask. Notes
//! are keyed by name, not hash, so they follow renames, and a note is stale when the name has
//! moved since the note was written or last edited: because its own source was updated, or
//! because an update of something it depends on moved it to a new version.

use std::time::{SystemTime, UNIX_EPOCH};

use alang_syntax::{AstPath, Diagnostic};
use rusqlite::{Connection, OptionalExtension, params};

use crate::codebase::{Codebase, not_found};
use crate::db::{DbResult, Kind, MemberRef, get_name, hash_of, internal};
use crate::libs::refuse_read_only;

/// The most bytes of text one note may hold.
pub const MAX_NOTE: usize = 16 << 10;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Note {
    /// Unique per name and never reused.
    pub id: u32,
    pub text: String,
    /// When the note was added, as `YYYY-MM-DDTHH:MM:SSZ`.
    pub created: String,
    /// The member the name pointed at when the note was added or last edited.
    pub at: MemberRef,
    /// The name points somewhere else now (its own update, or one of a dependency).
    pub stale: bool,
}

/// What `view` shows of a name's notes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NoteSummary {
    pub count: u32,
    pub stale: u32,
    /// The total length of the notes' text, in characters.
    pub chars: u64,
}

impl NoteSummary {
    /// The marker line, e.g. `; notes: 3 (1 stale), 412 chars`.
    pub fn marker(&self) -> String {
        let stale = if self.stale > 0 {
            format!(" ({} stale)", self.stale)
        } else {
            String::new()
        };
        format!("; notes: {}{stale}, {} chars", self.count, self.chars)
    }
}

/// Every note on one name (for export and import).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NoteSet {
    pub kind: Kind,
    pub name: String,
    pub notes: Vec<Note>,
}

/// `secs` since the Unix epoch as `YYYY-MM-DDTHH:MM:SSZ` (Hinnant's `civil_from_days`).
pub(crate) fn rfc3339(secs: u64) -> String {
    let z = (secs / 86400) as i64 + 719_468;
    let rem = secs % 86400;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!(
        "{y:04}-{m:02}-{d:02}T{:02}:{:02}:{:02}Z",
        rem / 3600,
        rem % 3600 / 60,
        rem % 60
    )
}

pub(crate) fn now() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs());
    rfc3339(secs)
}

/// The text as stored: trailing whitespace removed. Fails if nothing is left or it is too long.
fn checked_text<'a>(name: &str, text: &'a str) -> DbResult<&'a str> {
    let text = text.trim_end();
    if text.trim().is_empty() {
        return Err(Diagnostic::new(
            "notes.empty",
            format!("a note on `{name}` needs some text"),
        ));
    }
    if text.len() > MAX_NOTE {
        return Err(Diagnostic::new(
            "notes.too_large",
            format!(
                "the note is {} bytes, more than the limit of {MAX_NOTE}",
                text.len()
            ),
        )
        .hint("split it into several notes"));
    }
    Ok(text)
}

fn unknown_id(name: &str, id: u32) -> Diagnostic {
    Diagnostic::new("notes.unknown_id", format!("`{name}` has no note #{id}"))
        .hint(format!("list them with `notes {name}`"))
}

/// The kind and current member of `name`, which must be a current definition or type name.
/// Specs and laws take no notes: their source is their documentation.
fn current(conn: &Connection, name: &str) -> DbResult<(Kind, MemberRef)> {
    for kind in [Kind::Term, Kind::Data, Kind::Effect] {
        if let Some(m) = get_name(conn, kind, name)? {
            return Ok((kind, m));
        }
    }
    for kind in [Kind::Spec, Kind::Law] {
        if get_name(conn, kind, name)?.is_some() {
            return Err(Diagnostic::new(
                "notes.unsupported",
                format!(
                    "`{name}` is a {}; notes attach to definitions and types",
                    kind.as_str()
                ),
            )
            .hint("put the explanation in a note on the definition or type it is about"));
        }
    }
    Err(not_found(conn, name))
}

/// The notes on `(kind, name)`, by id, with staleness judged against `cur`.
pub(crate) fn load(
    conn: &Connection,
    kind: Kind,
    name: &str,
    cur: MemberRef,
) -> DbResult<Vec<Note>> {
    let mut stmt = conn
        .prepare(
            "SELECT id, text, created, at_hash, at_idx FROM notes
             WHERE kind = ?1 AND name = ?2 ORDER BY id",
        )
        .map_err(internal)?;
    let rows = stmt
        .query_map(params![kind.as_str(), name], |r| {
            Ok((
                r.get::<_, u32>(0)?,
                r.get::<_, String>(1)?,
                r.get::<_, String>(2)?,
                r.get::<_, Vec<u8>>(3)?,
                r.get::<_, u32>(4)?,
            ))
        })
        .map_err(internal)?;
    let mut out = Vec::new();
    for row in rows {
        let (id, text, created, h, idx) = row.map_err(internal)?;
        let at = MemberRef {
            hash: hash_of(h)?,
            idx,
        };
        out.push(Note {
            id,
            text,
            created,
            at,
            stale: at != cur,
        });
    }
    Ok(out)
}

fn insert(conn: &Connection, kind: Kind, name: &str, n: &Note) -> DbResult<()> {
    conn.execute(
        "INSERT INTO notes (kind, name, id, text, created, at_hash, at_idx)
         VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)",
        params![
            kind.as_str(),
            name,
            n.id,
            n.text,
            n.created,
            &n.at.hash.0[..],
            n.at.idx
        ],
    )
    .map_err(internal)?;
    Ok(())
}

fn next_id(conn: &Connection, kind: Kind, name: &str) -> DbResult<u32> {
    Ok(conn
        .query_row(
            "SELECT next FROM note_seq WHERE kind = ?1 AND name = ?2",
            params![kind.as_str(), name],
            |r| r.get::<_, u32>(0),
        )
        .optional()
        .map_err(internal)?
        .unwrap_or(1))
}

fn set_next(conn: &Connection, kind: Kind, name: &str, next: u32) -> DbResult<()> {
    conn.execute(
        "INSERT INTO note_seq (kind, name, next) VALUES (?1, ?2, ?3)
         ON CONFLICT(kind, name) DO UPDATE SET next = excluded.next",
        params![kind.as_str(), name, next],
    )
    .map_err(internal)?;
    Ok(())
}

/// Files `(kind, old)`'s notes and id sequence under `new`. Notes exist only for bound names, and
/// rename is the only way a name is unbound today, so any future way of unbinding a name must
/// also move or delete its notes.
pub(crate) fn rename_notes(conn: &Connection, kind: Kind, old: &str, new: &str) -> DbResult<()> {
    for sql in [
        "UPDATE notes SET name = ?3 WHERE kind = ?1 AND name = ?2",
        "UPDATE note_seq SET name = ?3 WHERE kind = ?1 AND name = ?2",
    ] {
        conn.execute(sql, params![kind.as_str(), old, new])
            .map_err(internal)?;
    }
    Ok(())
}

/// How many notes `(kind, name)` has.
pub(crate) fn count(conn: &Connection, kind: Kind, name: &str) -> DbResult<u32> {
    conn.query_row(
        "SELECT COUNT(*) FROM notes WHERE kind = ?1 AND name = ?2",
        params![kind.as_str(), name],
        |r| r.get(0),
    )
    .map_err(internal)
}

/// The summary `view` shows for `(kind, name)` bound to `cur`, or `None` with no notes.
pub(crate) fn summary(
    conn: &Connection,
    kind: Kind,
    name: &str,
    cur: MemberRef,
) -> DbResult<Option<NoteSummary>> {
    let ns = load(conn, kind, name, cur)?;
    if ns.is_empty() {
        return Ok(None);
    }
    Ok(Some(NoteSummary {
        count: ns.len() as u32,
        stale: ns.iter().filter(|n| n.stale).count() as u32,
        chars: ns.iter().map(|n| n.text.chars().count() as u64).sum(),
    }))
}

/// Every name with a note containing `text` (case-sensitive), with the matching ids, sorted by
/// name.
pub(crate) fn matching(conn: &Connection, text: &str) -> DbResult<Vec<(Kind, String, Vec<u32>)>> {
    let mut stmt = conn
        .prepare(
            "SELECT kind, name, id FROM notes WHERE instr(text, ?1) > 0
             ORDER BY name, kind, id",
        )
        .map_err(internal)?;
    let rows = stmt
        .query_map(params![text], |r| {
            Ok((
                r.get::<_, String>(0)?,
                r.get::<_, String>(1)?,
                r.get::<_, u32>(2)?,
            ))
        })
        .map_err(internal)?;
    let mut out: Vec<(Kind, String, Vec<u32>)> = Vec::new();
    for row in rows {
        let (k, name, id) = row.map_err(internal)?;
        let kind = Kind::parse(&k)?;
        match out.last_mut() {
            Some((lk, ln, ids)) if *lk == kind && *ln == name => ids.push(id),
            _ => out.push((kind, name, vec![id])),
        }
    }
    Ok(out)
}

impl Codebase {
    /// The notes on a current name, oldest first. `name` may be a unique short name, as for
    /// `notes_named`.
    pub fn notes(&self, name: &str) -> Result<Vec<Note>, Diagnostic> {
        self.notes_named(name).map(|(_, ns)| ns)
    }

    /// The full name `name` resolves to and its notes, oldest first. An exact current name
    /// comes first; otherwise `name` may be a short name that exactly one current data, effect
    /// or term name ends with (`.{name}`), library names included (`http.http-serve` for
    /// `lib.std.http.http-serve`) but not dependency mounts (`lib.NAME.lib.…`). Several such
    /// names are `store.ambiguous`; none is the exact lookup's `store.not_found`. A spec or law
    /// name, full or short (when no definition matches), is `notes.unsupported`.
    pub fn notes_named(&self, name: &str) -> Result<(String, Vec<Note>), Diagnostic> {
        let not_found = match current(&self.conn, name) {
            Ok((kind, cur)) => return Ok((name.to_string(), load(&self.conn, kind, name, cur)?)),
            Err(d) if d.code == "store.not_found" => d,
            Err(d) => return Err(d),
        };
        // Definitions first, so that a spec or law can't make a definition's short name
        // ambiguous; then specs and laws, so that their short names are `notes.unsupported`.
        let mut hits = self.ending_with(name, &[Kind::Data, Kind::Effect, Kind::Term])?;
        if hits.is_empty() {
            hits = self.ending_with(name, &[Kind::Spec, Kind::Law])?;
        }
        match hits.as_slice() {
            [] => Err(not_found),
            [full] => {
                let (kind, cur) = current(&self.conn, full)?;
                Ok((full.clone(), load(&self.conn, kind, full, cur)?))
            }
            _ => {
                let list: Vec<String> = hits.iter().map(|n| format!("`{n}`")).collect();
                Err(Diagnostic::new(
                    "store.ambiguous",
                    format!("`{name}` could be {}", list.join(", ")),
                )
                .at_path(&AstPath::root(name))
                .hint("pass the full name"))
            }
        }
    }

    /// The current names of `kinds` ending in `.{name}`, sorted, leaving out dependency mounts
    /// (`lib.NAME.lib.…`), which are hidden from short names as in the resolver.
    fn ending_with(&self, name: &str, kinds: &[Kind]) -> Result<Vec<String>, Diagnostic> {
        let suffix = format!(".{name}");
        let mut hits: Vec<String> = Vec::new();
        for &kind in kinds {
            for (n, _) in crate::db::names(&self.conn, kind)? {
                if n.ends_with(&suffix) && !crate::resolve::transitive(&n) {
                    hits.push(n);
                }
            }
        }
        hits.sort();
        hits.dedup();
        Ok(hits)
    }

    /// Every current name that has notes, data types first, then effects, then terms, each sorted by name
    /// (the order of `sources`). Like `sources`, it leaves out names under a mounted library.
    pub fn all_notes(&self) -> Result<Vec<NoteSet>, Diagnostic> {
        let mounted = crate::libs::mounted_filter(&self.conn)?;
        let mut all = self.all_notes_unfiltered()?;
        all.retain(|set| !mounted(&set.name));
        Ok(all)
    }

    /// Every current name that has notes, mounted library names included, in the order of
    /// `all_notes`.
    pub(crate) fn all_notes_unfiltered(&self) -> Result<Vec<NoteSet>, Diagnostic> {
        let mut out = Vec::new();
        for kind in [Kind::Data, Kind::Effect, Kind::Term] {
            for (name, cur) in crate::db::names(&self.conn, kind)? {
                let notes = load(&self.conn, kind, &name, cur)?;
                if !notes.is_empty() {
                    out.push(NoteSet { kind, name, notes });
                }
            }
        }
        Ok(out)
    }

    /// Adds `set`'s notes to its name as they are: ids, dates and stamps unchanged (`stale` is
    /// ignored and recomputed). The next id becomes one past the highest. For import, into a
    /// name with no notes yet. Ids within a set must be unique and must not clash with notes
    /// already on the name; a clash is an `internal` error and nothing is restored.
    ///
    /// There is no read-only check (plan D10): install calls this for a library's notes before
    /// its mount row exists. Callers outside install must not target mounted names; import
    /// restores only the tree's own names.
    pub fn restore_notes(&mut self, set: &NoteSet) -> Result<(), Diagnostic> {
        if set.kind.is_lockable() {
            return Err(Diagnostic::new(
                "notes.unsupported",
                format!(
                    "`{}` is {} {}; notes attach to definitions and types",
                    set.name,
                    if set.kind == Kind::Assumption {
                        "an"
                    } else {
                        "a"
                    },
                    set.kind.as_str()
                ),
            ));
        }
        let tx = self.conn.savepoint().map_err(internal)?;
        if get_name(&tx, set.kind, &set.name)?.is_none() {
            return Err(not_found(&tx, &set.name));
        }
        let mut next = next_id(&tx, set.kind, &set.name)?;
        for n in &set.notes {
            let text = checked_text(&set.name, &n.text)?;
            insert(
                &tx,
                set.kind,
                &set.name,
                &Note {
                    text: text.to_string(),
                    ..n.clone()
                },
            )?;
            let after =
                n.id.checked_add(1)
                    .ok_or_else(|| internal("note ids are exhausted"))?;
            next = next.max(after);
        }
        set_next(&tx, set.kind, &set.name, next)?;
        tx.commit().map_err(internal)?;
        Ok(())
    }

    /// Adds a note to a current name, stamped with its current member. Returns the note's id.
    pub fn note_add(&mut self, name: &str, text: &str) -> Result<u32, Diagnostic> {
        refuse_read_only(&self.conn, name)?;
        let tx = self.conn.savepoint().map_err(internal)?;
        let (kind, cur) = current(&tx, name)?;
        let text = checked_text(name, text)?;
        let id = next_id(&tx, kind, name)?;
        let note = Note {
            id,
            text: text.to_string(),
            created: now(),
            at: cur,
            stale: false,
        };
        insert(&tx, kind, name, &note)?;
        let next = id
            .checked_add(1)
            .ok_or_else(|| internal("note ids are exhausted"))?;
        set_next(&tx, kind, name, next)?;
        tx.commit().map_err(internal)?;
        Ok(id)
    }

    /// Replaces a note's text and re-stamps it with the name's current member, which clears
    /// staleness: editing a note says it has been re-checked.
    pub fn note_edit(&mut self, name: &str, id: u32, text: &str) -> Result<(), Diagnostic> {
        refuse_read_only(&self.conn, name)?;
        let tx = self.conn.savepoint().map_err(internal)?;
        let (kind, cur) = current(&tx, name)?;
        let text = checked_text(name, text)?;
        let n = tx
            .execute(
                "UPDATE notes SET text = ?4, at_hash = ?5, at_idx = ?6
                 WHERE kind = ?1 AND name = ?2 AND id = ?3",
                params![kind.as_str(), name, id, text, &cur.hash.0[..], cur.idx],
            )
            .map_err(internal)?;
        if n == 0 {
            return Err(unknown_id(name, id));
        }
        tx.commit().map_err(internal)?;
        Ok(())
    }

    /// Marks note `id` on `name` as written against `name`'s current member (as `note_edit`
    /// does, keeping its text): `alang migrate` re-points notes that were fresh in the old
    /// image (plan A15). Like `restore_notes`, it has no read-only check, so it also re-points
    /// a mounted library's notes.
    pub fn repoint_note(&mut self, kind: Kind, name: &str, id: u32) -> Result<(), Diagnostic> {
        let tx = self.conn.savepoint().map_err(internal)?;
        let cur = get_name(&tx, kind, name)?.ok_or_else(|| not_found(&tx, name))?;
        let n = tx
            .execute(
                "UPDATE notes SET at_hash = ?4, at_idx = ?5
                 WHERE kind = ?1 AND name = ?2 AND id = ?3",
                params![kind.as_str(), name, id, &cur.hash.0[..], cur.idx],
            )
            .map_err(internal)?;
        if n == 0 {
            return Err(unknown_id(name, id));
        }
        tx.commit().map_err(internal)?;
        Ok(())
    }

    /// Deletes a note. Its id is not reused.
    pub fn note_delete(&mut self, name: &str, id: u32) -> Result<(), Diagnostic> {
        refuse_read_only(&self.conn, name)?;
        let tx = self.conn.savepoint().map_err(internal)?;
        let (kind, _) = current(&tx, name)?;
        let n = tx
            .execute(
                "DELETE FROM notes WHERE kind = ?1 AND name = ?2 AND id = ?3",
                params![kind.as_str(), name, id],
            )
            .map_err(internal)?;
        if n == 0 {
            return Err(unknown_id(name, id));
        }
        tx.commit().map_err(internal)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dates_are_rfc3339() {
        assert_eq!(rfc3339(0), "1970-01-01T00:00:00Z");
        assert_eq!(rfc3339(951_782_400), "2000-02-29T00:00:00Z");
        assert_eq!(rfc3339(1_700_000_000), "2023-11-14T22:13:20Z");
    }
}
