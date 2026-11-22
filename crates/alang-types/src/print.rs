//! Internal types → canonical surface types: flattened arrows, readable variable names.

use std::collections::{HashMap, HashSet};

use alang_syntax::Type as SType;

use crate::ty::{Scheme, TvId, Tvs, Ty, letter_name};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum Key {
    Var(TvId),
    Skolem(u32),
    Gen(u32),
}

/// Assigns names to variables, skolems and scheme parameters. One `Namer` per printed message, so
/// that related types (expected and actual, say) use the same names. A name is never handed out
/// twice, so distinct things always print differently.
#[derive(Debug, Default)]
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
        let key = Key::Var(v);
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

impl Tvs {
    pub fn to_surface(&self, t: &Ty, namer: &mut Namer) -> SType {
        let t = self.zonk(t);
        name_skolems(&t, namer);
        surface_of(&t, namer)
    }

    /// Like `to_surface`, for a type that mentions `Gen(i)` (a constructor field, say): `Gen(i)`
    /// is printed as `params[i]`.
    pub fn to_surface_with_params(&self, t: &Ty, params: &[String], namer: &mut Namer) -> SType {
        for (i, p) in params.iter().enumerate() {
            namer.claim(Key::Gen(i as u32), p);
        }
        self.to_surface(t, namer)
    }

    /// Texts of two types printed with shared variable names, for expected/actual pairs.
    pub fn show_pair(&self, a: &Ty, b: &Ty) -> (String, String) {
        let (a, b) = (self.zonk(a), self.zonk(b));
        let mut namer = Namer::new();
        name_skolems(&a, &mut namer);
        name_skolems(&b, &mut namer);
        (
            type_text(&surface_of(&a, &mut namer)),
            type_text(&surface_of(&b, &mut namer)),
        )
    }
}

impl Scheme {
    pub fn to_surface(&self) -> SType {
        let mut namer = Namer::new();
        let names: Vec<String> = self
            .vars
            .iter()
            .enumerate()
            .map(|(i, v)| namer.claim(Key::Gen(i as u32), &v.name))
            .collect();
        name_skolems(&self.ty, &mut namer);
        let body = surface_of(&self.ty, &mut namer);
        if names.is_empty() {
            body
        } else {
            SType::Forall(names, Box::new(body))
        }
    }
}

/// Names every skolem in `t` before any variable is named, so skolems keep their own names.
fn name_skolems(t: &Ty, namer: &mut Namer) {
    match t {
        Ty::Skolem(id, n) => {
            namer.claim(Key::Skolem(*id), n);
        }
        Ty::Con(_, xs) => xs.iter().for_each(|x| name_skolems(x, namer)),
        Ty::Fun(a, r) => {
            name_skolems(a, namer);
            name_skolems(r, namer);
        }
        Ty::Var(_) | Ty::Gen(_) => {}
    }
}

/// `t` must be zonked, with skolems and `Gen`s already named.
fn surface_of(t: &Ty, namer: &mut Namer) -> SType {
    match t {
        Ty::Var(v) => SType::Var(namer.var_name(*v)),
        Ty::Skolem(id, n) => SType::Var(namer.claim(Key::Skolem(*id), n)),
        Ty::Gen(i) => SType::Var(
            namer
                .names
                .get(&Key::Gen(*i))
                .unwrap_or_else(|| panic!("Gen({i}) has no name; use to_surface_with_params"))
                .clone(),
        ),
        Ty::Con(n, xs) => SType::Con(n.clone(), xs.iter().map(|x| surface_of(x, namer)).collect()),
        Ty::Fun(..) => {
            let mut args = Vec::new();
            let mut cur = t;
            while let Ty::Fun(a, r) = cur {
                args.push(surface_of(a, namer));
                cur = r;
            }
            SType::Fun(args, Box::new(surface_of(cur, namer)))
        }
    }
}
