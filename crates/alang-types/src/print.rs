//! Internal types → canonical surface types: flattened arrows, readable variable names, and
//! effect rows (minimal for people, exact for round trips).

use std::collections::{HashMap, HashSet};

use alang_syntax::{EffLabel, EffRow, Type as SType};

use crate::effects::Labels;
use crate::ty::{Scheme, TvId, Tvs, Ty, ULabel, letter_name};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Key {
    Var(TvId),
    Skolem(u32),
    Gen(u32),
    RowGen(u32),
}

/// Assigns names to variables, skolems and scheme parameters. One `Namer` per printed message, so
/// that related types (expected and actual, say) use the same names. A name is never handed out
/// twice, so distinct things always print differently.
#[derive(Debug, Default, Clone)]
pub struct Namer {
    names: HashMap<Key, String>,
    used: HashSet<String>,
}

impl Namer {
    pub fn new() -> Self {
        Self::default()
    }

    /// `wanted` if it is free, otherwise `wanted{k}` for the smallest free k >= 1.
    fn claim(&mut self, key: Key, wanted: &str) -> String {
        if let Some(n) = self.names.get(&key) {
            return n.clone();
        }
        let name = if self.used.contains(wanted) {
            (1..)
                .map(|k| format!("{wanted}{k}"))
                .find(|n| !self.used.contains(n))
                .expect("infinitely many names")
        } else {
            wanted.to_string()
        };
        self.used.insert(name.clone());
        self.names.insert(key, name.clone());
        name
    }

    fn var_name(&mut self, v: TvId) -> String {
        self.fresh_letter(Key::Var(v))
    }

    /// `key`'s name, or else the first letter name not handed out yet.
    fn fresh_letter(&mut self, key: Key) -> String {
        if let Some(n) = self.names.get(&key) {
            return n.clone();
        }
        let name = (0..)
            .map(letter_name)
            .find(|n| !self.used.contains(n))
            .expect("infinitely many names");
        self.used.insert(name.clone());
        self.names.insert(key, name.clone());
        name
    }
}

/// Canonical text of a surface type.
pub fn type_text(t: &SType) -> String {
    t.to_sexpr().to_string()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// For people: row variables that occur once are elided, and so is an empty row; arrows
    /// flatten across a row that is part of the next arrow's (`within_next`).
    Display,
    /// For round trips through `annotation`: every row is printed.
    Exact,
}

struct Printer<'n> {
    namer: &'n mut Namer,
    mode: Mode,
    /// Whether arrows flatten across a row that is part of the next arrow's (`within_next`).
    flatten: bool,
    /// How often each row tail occurs in everything this printer prints (rows it hides apart).
    counts: HashMap<Key, usize>,
    /// `RowGen` names in the order they were first printed (for the `forall`).
    shown_row_gens: Vec<String>,
}

fn key_of(t: &Ty) -> Key {
    match t {
        Ty::Var(v) => Key::Var(*v),
        Ty::Skolem(id, _) => Key::Skolem(*id),
        Ty::Gen(i) => Key::Gen(*i),
        Ty::RowGen(i) => Key::RowGen(*i),
        other => panic!("not a row tail: {other:?}"),
    }
}

/// An arrow's row as labels and tail. A bare tail (a row variable, row skolem or `RowGen` not
/// wrapped in a `Row`, as a hand-built scheme may have) is `[| tail]`.
fn row_of(e: &Ty) -> (Labels, &[ULabel], Option<&Ty>) {
    match e {
        Ty::Row(l, u, tail) => (*l, u, tail.as_deref()),
        t @ (Ty::Var(_) | Ty::Skolem(..) | Ty::RowGen(_)) => (Labels::EMPTY, &[], Some(t)),
        other => panic!("an arrow's effect is not a row: {other:?}"),
    }
}

/// Whether the arrow row `e` is part of the row of the arrow `next` that its arrow returns: the
/// same tail, and no label `next`'s row lacks (a user label compared by name and equal
/// arguments), so a partial application's effects are a subset of the full call's. This is how
/// inference types a callback called with every argument. Display flattens across such a row to
/// the multi-argument form `(-> A B (! ROW C))`, whose partial applications the parser leaves
/// open (holes), as it does for a pure arrow. The row is not counted as an occurrence of its
/// tail, since it is not shown.
fn within_next(e: &Ty, next: &Ty) -> bool {
    let Ty::Fun(_, next_e, _) = next else {
        return false;
    };
    match (row_of(e), row_of(next_e)) {
        ((labels, user, Some(tail)), (next_labels, next_user, Some(next_tail))) => {
            key_of(tail) == key_of(next_tail)
                && next_labels.contains(labels)
                && user.iter().all(|u| next_user.contains(u))
        }
        _ => false,
    }
}

/// Whether a type argument is a row: a data type's row argument (H10), which is always a `Row`
/// node once zonked, or a bare `RowGen` in a hand-built scheme.
fn is_row_arg(t: &Ty) -> bool {
    matches!(t, Ty::Row(..) | Ty::RowGen(_))
}

/// Counts the occurrences of each row tail in `t`, leaving out the rows `flatten` hides
/// (`within_next`).
fn count_rows(t: &Ty, flatten: bool, out: &mut HashMap<Key, usize>) {
    match t {
        Ty::Con(_, xs) => {
            for x in xs {
                if is_row_arg(x) {
                    count_row(x, flatten, out);
                } else {
                    count_rows(x, flatten, out);
                }
            }
        }
        Ty::Fun(a, e, r) => {
            count_rows(a, flatten, out);
            // A hidden row shows nothing, its user labels' arguments included.
            if !(flatten && within_next(e, r)) {
                count_row(e, flatten, out);
            }
            count_rows(r, flatten, out);
        }
        _ => {}
    }
}

/// Counts a row's tail, and the row tails in its labels' arguments.
fn count_row(e: &Ty, flatten: bool, out: &mut HashMap<Key, usize>) {
    let (_, user, tail) = row_of(e);
    for x in user.iter().flat_map(|u| &u.args) {
        count_rows(x, flatten, out);
    }
    if let Some(tail) = tail {
        *out.entry(key_of(tail)).or_default() += 1;
    }
}

impl Printer<'_> {
    /// `flatten` only applies to `Mode::Display`.
    fn new(
        namer: &mut Namer,
        mode: Mode,
        flatten: bool,
        counts: HashMap<Key, usize>,
    ) -> Printer<'_> {
        Printer {
            namer,
            mode,
            flatten: flatten && mode == Mode::Display,
            counts,
            shown_row_gens: vec![],
        }
    }

    fn row_tail_name(&mut self, t: &Ty) -> String {
        match t {
            Ty::Var(v) => self.namer.claim(Key::Var(*v), "e"),
            Ty::Skolem(id, n) => self.namer.claim(Key::Skolem(*id), n),
            Ty::RowGen(i) => {
                let fresh = !self.namer.names.contains_key(&Key::RowGen(*i));
                let n = self.namer.claim(Key::RowGen(*i), "e");
                if fresh {
                    self.shown_row_gens.push(n.clone());
                }
                n
            }
            other => panic!("not a row tail: {other:?}"),
        }
    }

    /// How an arrow's row is shown, or `None` for nothing (no `!`).
    fn row(&mut self, e: &Ty) -> Option<EffRow> {
        self.row_elided(e, self.mode == Mode::Display)
    }

    /// `row`, eliding a tail that occurs once only when `elide` is set.
    fn row_elided(&mut self, e: &Ty, elide: bool) -> Option<EffRow> {
        let (labels, user, tail) = row_of(e);
        let tail = match tail {
            Some(t) if elide && self.counts.get(&key_of(t)) == Some(&1) => None,
            Some(t) => Some(self.row_tail_name(t)),
            None => None,
        };
        let mut labels: Vec<EffLabel> = labels
            .names()
            .into_iter()
            .map(|n| EffLabel::Builtin(n.to_string()))
            .collect();
        // User labels after the builtins, sorted by printed name (H3).
        let mut user: Vec<&ULabel> = user.iter().collect();
        user.sort_by(|a, b| a.name.cmp(&b.name));
        for u in user {
            let args = u.args.iter().map(|x| surface_of(x, self)).collect();
            labels.push(EffLabel::User(u.name.clone(), args));
        }
        if self.mode == Mode::Display && labels.is_empty() && tail.is_none() {
            return None;
        }
        Some(EffRow { labels, tail })
    }

    /// A data type's row argument (H10). Nothing in it is left out: data arguments are
    /// invariant, so eliding a tail would show a less general type. An empty row is `[]`, and a
    /// bare tail is the row variable, written as a type variable (`(Handler e)`), as the parser
    /// reads it, so printed source round-trips.
    fn row_arg(&mut self, x: &Ty) -> SType {
        if let (labels, [], Some(tail)) = row_of(x)
            && labels.is_empty()
        {
            return SType::Var(self.row_tail_name(tail));
        }
        SType::Row(self.row_elided(x, false).unwrap_or(EffRow {
            labels: vec![],
            tail: None,
        }))
    }
}

impl Tvs {
    /// Display form: row variables that occur once are elided, and so is an empty row.
    pub fn to_surface(&self, t: &Ty, namer: &mut Namer) -> SType {
        self.surface(t, namer, Mode::Display)
    }

    /// Exact form: every row is printed, and arrows never flatten across a row.
    pub fn to_surface_exact(&self, t: &Ty, namer: &mut Namer) -> SType {
        self.surface(t, namer, Mode::Exact)
    }

    fn surface(&self, t: &Ty, namer: &mut Namer, mode: Mode) -> SType {
        let t = self.zonk(t);
        name_skolems(&t, namer);
        let flatten = mode == Mode::Display;
        let mut counts = HashMap::new();
        count_rows(&t, flatten, &mut counts);
        surface_of(&t, &mut Printer::new(namer, mode, flatten, counts))
    }

    /// Like `to_surface`, for a type that mentions `Gen(i)` (a constructor field, say): `Gen(i)`
    /// is printed as `params[i]`.
    pub fn to_surface_with_params(&self, t: &Ty, params: &[String], namer: &mut Namer) -> SType {
        for (i, p) in params.iter().enumerate() {
            namer.claim(Key::Gen(i as u32), p);
        }
        self.to_surface(t, namer)
    }

    /// Texts of two types printed with shared variable names, for expected/actual pairs. Two
    /// different types that would print alike flattened (their partial applications differ) are
    /// printed curried. Either may be a row (unifying rows, or labels' arguments, can fail on
    /// one): a row is printed as a row, `[io | e]`.
    pub fn show_pair(&self, a: &Ty, b: &Ty) -> (String, String) {
        self.show_pair_in(a, b, &mut Namer::new())
    }

    /// `show_pair` with names shared with other text of the same message.
    pub fn show_pair_in(&self, a: &Ty, b: &Ty, namer: &mut Namer) -> (String, String) {
        let (a, b) = (self.zonk(a), self.zonk(b));
        // The flattened attempt names on a copy, so a curried retry starts from `namer` as given.
        let mut trial = namer.clone();
        let shown = self.pair_texts(&a, &b, true, &mut trial);
        if shown.0 == shown.1 && a != b {
            return self.pair_texts(&a, &b, false, namer);
        }
        *namer = trial;
        shown
    }

    fn pair_texts(&self, a: &Ty, b: &Ty, flatten: bool, namer: &mut Namer) -> (String, String) {
        name_skolems(a, namer);
        name_skolems(b, namer);
        let mut counts = HashMap::new();
        for t in [a, b] {
            if self.is_row(t) {
                // As an arrow's row is counted: its tail, and its labels' arguments.
                count_rows(
                    &Ty::arrow(Ty::unit(), t.clone(), Ty::unit()),
                    flatten,
                    &mut counts,
                );
            } else {
                count_rows(t, flatten, &mut counts);
            }
        }
        let mut p = Printer::new(namer, Mode::Display, flatten, counts);
        let mut show = |t: &Ty| {
            if self.is_row(t) {
                p.row(t)
                    .map_or_else(|| "[]".to_string(), |r| r.to_sexpr().to_string())
            } else {
                type_text(&surface_of(t, &mut p))
            }
        };
        let sa = show(a);
        let sb = show(b);
        (sa, sb)
    }

    /// A row's text, every tail shown: `[io exn | e]`, `[]`, `e`.
    pub fn row_text(&self, row: &Ty, namer: &mut Namer) -> String {
        let z = self.zonk(row);
        name_skolems(&z, namer);
        let mut p = Printer::new(namer, Mode::Exact, false, HashMap::new());
        p.row(&z)
            .expect("exact rows always show")
            .to_sexpr()
            .to_string()
    }

    /// A local's scheme in text that shares `namer` with other types (a hole's report, TH1):
    /// shown as `Scheme::to_surface` shows one, `(forall (c) (-> c c))`, with the quantified
    /// variables given letters nothing else in the text uses. Its free variables are named as
    /// `to_surface` names them.
    pub fn scheme_surface(&self, s: &Scheme, namer: &mut Namer) -> SType {
        // Each scheme's `Gen`s and `RowGen`s are its own: forget any earlier names for them,
        // and this scheme's once printed (still marked used, so they are not handed out again).
        forget_gens(namer);
        let shown = self.scheme_surface_in(s, namer);
        forget_gens(namer);
        shown
    }

    /// Claims the names of every skolem in `ts` (zonked), so that variables named later keep
    /// off them: a user's `a` stays `a`.
    pub(crate) fn claim_skolems(&self, ts: &[&Ty], namer: &mut Namer) {
        for t in ts {
            name_skolems(&self.zonk(t), namer);
        }
    }

    fn scheme_surface_in(&self, s: &Scheme, namer: &mut Namer) -> SType {
        let ty = self.zonk(&s.ty);
        name_skolems(&ty, namer);
        let mut names: Vec<String> = (0..s.vars.len())
            .map(|i| namer.fresh_letter(Key::Gen(i as u32)))
            .collect();
        let mut counts = HashMap::new();
        count_rows(&ty, true, &mut counts);
        let mut p = Printer::new(namer, Mode::Display, true, counts);
        let body = surface_of(&ty, &mut p);
        names.extend(p.shown_row_gens);
        if names.is_empty() {
            body
        } else {
            SType::Forall(names, Box::new(body))
        }
    }
}

impl Scheme {
    /// Display form (see `Tvs::to_surface`). Shown row variables are listed in the `forall`.
    pub fn to_surface(&self) -> SType {
        self.surface(Mode::Display)
    }

    /// Exact form: every row is printed; it round-trips through `annotation`.
    pub fn to_surface_exact(&self) -> SType {
        self.surface(Mode::Exact)
    }

    fn surface(&self, mode: Mode) -> SType {
        let mut namer = Namer::new();
        let mut names: Vec<String> = self
            .vars
            .iter()
            .enumerate()
            .map(|(i, v)| namer.claim(Key::Gen(i as u32), &v.name))
            .collect();
        name_skolems(&self.ty, &mut namer);
        let flatten = mode == Mode::Display;
        let mut counts = HashMap::new();
        count_rows(&self.ty, flatten, &mut counts);
        let mut p = Printer::new(&mut namer, mode, flatten, counts);
        let body = surface_of(&self.ty, &mut p);
        names.extend(p.shown_row_gens);
        if names.is_empty() {
            body
        } else {
            SType::Forall(names, Box::new(body))
        }
    }
}

fn forget_gens(namer: &mut Namer) {
    namer
        .names
        .retain(|k, _| !matches!(k, Key::Gen(_) | Key::RowGen(_)));
}

/// Names every skolem in `t` before any variable is named, so skolems keep their own names.
fn name_skolems(t: &Ty, namer: &mut Namer) {
    match t {
        Ty::Skolem(id, n) => {
            namer.claim(Key::Skolem(*id), n);
        }
        Ty::Con(_, xs) => xs.iter().for_each(|x| name_skolems(x, namer)),
        Ty::Fun(a, e, r) => {
            name_skolems(a, namer);
            name_skolems(e, namer);
            name_skolems(r, namer);
        }
        Ty::Row(_, u, tail) => {
            for x in u.iter().flat_map(|u| &u.args) {
                name_skolems(x, namer);
            }
            if let Some(tail) = tail {
                name_skolems(tail, namer);
            }
        }
        Ty::Var(_) | Ty::Gen(_) | Ty::RowGen(_) => {}
    }
}

/// `t` must be zonked, with skolems and `Gen`s already named.
fn surface_of(t: &Ty, p: &mut Printer) -> SType {
    match t {
        Ty::Var(v) => SType::Var(p.namer.var_name(*v)),
        Ty::Skolem(id, n) => SType::Var(p.namer.claim(Key::Skolem(*id), n)),
        Ty::Gen(i) => SType::Var(
            p.namer
                .names
                .get(&Key::Gen(*i))
                .unwrap_or_else(|| panic!("Gen({i}) has no name; use to_surface_with_params"))
                .clone(),
        ),
        Ty::Con(n, xs) => SType::Con(
            n.clone(),
            xs.iter()
                .map(|x| {
                    if is_row_arg(x) {
                        p.row_arg(x)
                    } else {
                        surface_of(x, p)
                    }
                })
                .collect(),
        ),
        Ty::Fun(..) => {
            let mut args = Vec::new();
            let mut cur = t;
            loop {
                let Ty::Fun(a, e, r) = cur else {
                    unreachable!("the loop only continues on arrows")
                };
                args.push(surface_of(a, p));
                if p.flatten && within_next(e, r) {
                    cur = r;
                    continue;
                }
                match p.row(e) {
                    None if matches!(**r, Ty::Fun(..)) => cur = r,
                    None => return SType::Fun(args, Box::new(surface_of(r, p))),
                    Some(row) => {
                        let res = surface_of(r, p);
                        return SType::Fun(args, Box::new(SType::Eff(row, Box::new(res))));
                    }
                }
            }
        }
        Ty::Row(..) | Ty::RowGen(_) => panic!("a row outside an arrow; print it with row_text"),
    }
}
