//! The codebase: a SQLite file of content-addressed definitions with a mutable namespace.

use std::path::Path;

use alang_syntax::{AstPath, Diagnostic, TopLevel, parse_program};
use alang_types::{Checked, Env, check_program, type_text};
use rusqlite::Connection;

use crate::batch::{HashError, HashedBatch, hash_batch};
use crate::db::*;
use crate::hash::Hash;
use crate::refs::{data_refs, term_refs};
use crate::suggest_name;
use crate::view::{View, load_data_group, load_view, unnamed};

pub struct Codebase {
    conn: Connection,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Item {
    pub kind: Kind,
    /// The current name, or `Name#hash` for an unnamed member.
    pub name: String,
    pub hash: Hash,
    pub idx: u32,
    /// The definition's canonical type, or the data type's head (`(List a)`). Empty when unknown
    /// (an unnamed definition).
    pub type_text: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Defined {
    pub items: Vec<Item>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Moved {
    pub kind: Kind,
    pub name: String,
    pub old: Option<MemberRef>,
    pub new: MemberRef,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TodoItem {
    pub kind: Kind,
    pub name: String,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Updated {
    pub moved: Vec<Moved>,
    pub todo: Vec<TodoItem>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Viewed {
    pub item: Item,
    pub source: String,
}

type Res<T> = Result<T, Vec<Diagnostic>>;

fn one(d: Diagnostic) -> Vec<Diagnostic> {
    vec![d]
}

pub(crate) fn kind_of(f: &TopLevel) -> Kind {
    match f {
        TopLevel::Data(_) => Kind::Data,
        TopLevel::Def(_) => Kind::Term,
    }
}

fn hash_error(e: HashError) -> Diagnostic {
    internal(format!("{e:?}"))
}

fn data_head(name: &str, params: usize) -> String {
    if params == 0 {
        name.to_string()
    } else {
        let ps: Vec<String> = (0..params).map(alang_types::letter_name).collect();
        format!("({name} {})", ps.join(" "))
    }
}

/// A checked and hashed batch, not yet stored.
pub(crate) struct Prepared {
    pub forms: Vec<TopLevel>,
    pub checked: Checked,
    pub batch: HashedBatch,
}

impl Prepared {
    pub fn new_ref(&self, kind: Kind, name: &str) -> MemberRef {
        let names = match kind {
            Kind::Data => &self.batch.data_names,
            Kind::Term => &self.batch.term_names,
        };
        let (_, hash, idx) = names
            .iter()
            .find(|(n, ..)| n == name)
            .expect("the batch defines this name");
        MemberRef {
            hash: *hash,
            idx: *idx,
        }
    }

    /// The canonical source of the form defining `name`.
    fn source_of(&self, name: &str) -> String {
        self.forms
            .iter()
            .find(|f| f.name() == name)
            .map(|f| f.to_sexpr().to_string())
            .expect("source_of: the batch has a form defining this name")
    }

    fn items(&self) -> Vec<Item> {
        let data = self.batch.data_names.iter().map(|(n, h, i)| Item {
            kind: Kind::Data,
            name: n.clone(),
            hash: *h,
            idx: *i,
            type_text: data_head(n, self.checked.env.data(n).map_or(0, |d| d.params.len())),
        });
        let terms = self.batch.term_names.iter().map(|(n, h, i)| Item {
            kind: Kind::Term,
            name: n.clone(),
            hash: *h,
            idx: *i,
            type_text: self
                .checked
                .defs
                .iter()
                .find(|d| &d.name == n)
                .map(|d| type_text(&d.scheme.to_surface()))
                .unwrap_or_default(),
        });
        data.chain(terms).collect()
    }
}

/// Checks and hashes `forms` against the current namespace minus the names they define.
pub(crate) fn prepare(conn: &Connection, forms: Vec<TopLevel>) -> Res<Prepared> {
    let exclude: Vec<(Kind, String)> = forms
        .iter()
        .map(|f| (kind_of(f), f.name().to_string()))
        .collect();
    let view = load_view(conn, &exclude).map_err(one)?;
    let checked = check_program(&view.env, &forms)?;
    let batch = hash_batch(&checked, &forms, &view).map_err(|e| one(hash_error(e)))?;
    Ok(Prepared {
        forms,
        checked,
        batch,
    })
}

/// Stores a prepared batch's groups, members and dependencies (names are bound separately).
pub(crate) fn store(conn: &Connection, p: &Prepared) -> DbResult<()> {
    for g in &p.batch.data_groups {
        insert_group(conn, Kind::Data, &g.hash, &g.bytes)?;
    }
    for g in &p.batch.term_groups {
        insert_group(conn, Kind::Term, &g.hash, &g.bytes)?;
    }
    for (name, h, i) in &p.batch.data_names {
        let m = MemberRef { hash: *h, idx: *i };
        let fo = p.checked.env.data(name).is_some_and(|d| d.first_order);
        insert_member(
            conn,
            m,
            &MemberRow {
                kind: Kind::Data,
                display_name: name.clone(),
                source: p.source_of(name),
                first_order: fo,
            },
        )?;
        let g = p
            .batch
            .data_groups
            .iter()
            .find(|g| g.hash == *h)
            .expect("group is in the batch");
        for r in data_refs(&g.members[*i as usize], *h) {
            if r != m {
                insert_dep(conn, m, r)?;
            }
        }
    }
    for (name, h, i) in &p.batch.term_names {
        let m = MemberRef { hash: *h, idx: *i };
        insert_member(
            conn,
            m,
            &MemberRow {
                kind: Kind::Term,
                display_name: name.clone(),
                source: p.source_of(name),
                first_order: false,
            },
        )?;
        let g = p
            .batch
            .term_groups
            .iter()
            .find(|g| g.hash == *h)
            .expect("group is in the batch");
        for r in term_refs(&g.members[*i as usize], *h) {
            if r != m {
                insert_dep(conn, m, r)?;
            }
        }
    }
    Ok(())
}

/// Points every name the batch defines at its new member, clearing its todo entry.
///
/// A name that already points at its new member with the same source is a no-op: its todo entry
/// is still cleared, but nothing is logged and no `Moved` is reported for it. Propagation
/// (Task 4) relies on this to tell real moves from re-checks that changed nothing.
pub(crate) fn bind(conn: &Connection, p: &Prepared, cause: &str) -> DbResult<Vec<Moved>> {
    let mut out = Vec::new();
    let all = p
        .batch
        .data_names
        .iter()
        .map(|n| (Kind::Data, n))
        .chain(p.batch.term_names.iter().map(|n| (Kind::Term, n)));
    for (kind, (name, h, i)) in all {
        let new = MemberRef { hash: *h, idx: *i };
        let old = get_name(conn, kind, name)?;
        let source = p.source_of(name);
        clear_todo(conn, kind, name)?;
        if old == Some(new) && name_source(conn, kind, name)?.as_deref() == Some(source.as_str()) {
            continue;
        }
        set_name(conn, kind, name, Some((new, &source)), cause)?;
        out.push(Moved {
            kind,
            name: name.clone(),
            old,
            new,
        });
    }
    Ok(out)
}

fn not_found(conn: &Connection, name: &str) -> Diagnostic {
    let d = Diagnostic::new("store.not_found", format!("nothing is named `{name}`"))
        .at_path(&AstPath::root(name));
    match suggest_name(conn, name) {
        Some(s) => d.hint(format!("did you mean `{s}`?")),
        None => d,
    }
}

impl Codebase {
    pub fn open(path: impl AsRef<Path>) -> Result<Codebase, Diagnostic> {
        let conn = Connection::open(path).map_err(internal)?;
        init(&conn)?;
        Ok(Codebase { conn })
    }

    pub fn open_in_memory() -> Result<Codebase, Diagnostic> {
        let conn = Connection::open_in_memory().map_err(internal)?;
        init(&conn)?;
        Ok(Codebase { conn })
    }

    /// Adds new names: data types and definitions that may refer to each other and to anything
    /// already named.
    pub fn define(&mut self, source: &str) -> Res<Defined> {
        let forms = parse_program(source)?;
        let mut errs = Vec::new();
        for f in &forms {
            if get_name(&self.conn, kind_of(f), f.name())
                .map_err(one)?
                .is_some()
            {
                errs.push(
                    Diagnostic::new(
                        "store.name_exists",
                        format!("`{}` is already defined", f.name()),
                    )
                    .at_path(&AstPath::root(f.name()))
                    .hint("use update to replace it"),
                );
            }
        }
        if !errs.is_empty() {
            return Err(errs);
        }
        let tx = self.conn.transaction().map_err(|e| one(internal(e)))?;
        let p = prepare(&tx, forms)?;
        store(&tx, &p).map_err(one)?;
        bind(&tx, &p, "define").map_err(one)?;
        tx.commit().map_err(|e| one(internal(e)))?;
        Ok(Defined { items: p.items() })
    }

    /// The checker environment of the current namespace (for evaluating expressions).
    pub fn env(&self) -> Result<Env, Diagnostic> {
        Ok(load_view(&self.conn, &[])?.env)
    }

    fn lookup(&self, name: &str) -> Result<(Kind, MemberRef), Diagnostic> {
        if let Some(m) = get_name(&self.conn, Kind::Term, name)? {
            return Ok((Kind::Term, m));
        }
        if let Some(m) = get_name(&self.conn, Kind::Data, name)? {
            return Ok((Kind::Data, m));
        }
        Err(not_found(&self.conn, name))
    }

    /// Describes member `m` under `name` (a current name bound to it), or under its
    /// `Name#hash` display name when `name` is `None`.
    fn item(
        &self,
        view: &View,
        m: MemberRef,
        kind: Kind,
        name: Option<String>,
    ) -> Result<Item, Diagnostic> {
        let current = name.is_some();
        let name = match name {
            Some(n) => n,
            None => unnamed(&self.conn, m)?,
        };
        let type_text = match kind {
            Kind::Term => view
                .env
                .globals
                .get(&name)
                .filter(|_| current)
                .map(|s| type_text(&s.to_surface()))
                .unwrap_or_default(),
            Kind::Data => {
                let arity = match view.data_names.get(&m).and_then(|n| view.env.data(n)) {
                    Some(d) => d.params.len(),
                    None => {
                        load_data_group(&self.conn, m.hash)?
                            .get(m.idx as usize)
                            .ok_or_else(|| internal("member index out of range"))?
                            .params as usize
                    }
                };
                data_head(&name, arity)
            }
        };
        Ok(Item {
            kind,
            name,
            hash: m.hash,
            idx: m.idx,
            type_text,
        })
    }

    /// One item per current name bound to `m`, or its `Name#hash` display when it has none.
    fn items_of(&self, view: &View, m: MemberRef) -> Result<Vec<Item>, Diagnostic> {
        let row = member(&self.conn, m)?.ok_or_else(|| internal("missing member row"))?;
        let current: Vec<String> = names_pointing_to(&self.conn, row.kind, &m.hash)?
            .into_iter()
            .filter(|(_, r)| *r == m)
            .map(|(n, _)| n)
            .collect();
        if current.is_empty() {
            return Ok(vec![self.item(view, m, row.kind, None)?]);
        }
        current
            .into_iter()
            .map(|n| self.item(view, m, row.kind, Some(n)))
            .collect()
    }

    /// Items for every member in `ms`, sorted by name.
    fn items_sorted(&self, view: &View, ms: Vec<MemberRef>) -> Result<Vec<Item>, Diagnostic> {
        let mut out = Vec::new();
        for m in ms {
            out.extend(self.items_of(view, m)?);
        }
        out.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(out)
    }

    pub fn view(&self, name: &str) -> Result<Viewed, Diagnostic> {
        let (kind, m) = self.lookup(name)?;
        let view = load_view(&self.conn, &[])?;
        let source =
            name_source(&self.conn, kind, name)?.ok_or_else(|| internal("missing name source"))?;
        Ok(Viewed {
            item: self.item(&view, m, kind, Some(name.to_string()))?,
            source,
        })
    }

    /// Every current name starting with `prefix`, sorted.
    pub fn ls(&self, prefix: &str) -> Result<Vec<Item>, Diagnostic> {
        let view = load_view(&self.conn, &[])?;
        let mut out = Vec::new();
        for kind in [Kind::Data, Kind::Term] {
            for (n, m) in names(&self.conn, kind)? {
                if n.starts_with(prefix) {
                    out.push(self.item(&view, m, kind, Some(n))?);
                }
            }
        }
        out.sort_by(|a, b| a.name.cmp(&b.name));
        Ok(out)
    }

    pub fn dependents(&self, name: &str) -> Result<Vec<Item>, Diagnostic> {
        let (_, m) = self.lookup(name)?;
        let view = load_view(&self.conn, &[])?;
        self.items_sorted(&view, dependents(&self.conn, m)?)
    }

    pub fn dependencies(&self, name: &str) -> Result<Vec<Item>, Diagnostic> {
        let (_, m) = self.lookup(name)?;
        let view = load_view(&self.conn, &[])?;
        self.items_sorted(&view, dependencies(&self.conn, m)?)
    }

    pub fn history(&self, name: &str) -> Result<Vec<LogEntry>, Diagnostic> {
        log(&self.conn, name)
    }

    pub fn todo(&self) -> Result<Vec<TodoItem>, Diagnostic> {
        Ok(todos(&self.conn)?
            .into_iter()
            .map(|(kind, name, reason)| TodoItem { kind, name, reason })
            .collect())
    }
}
