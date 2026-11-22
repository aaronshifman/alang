//! Internal types → canonical surface types: flattened arrows, readable variable names.

use std::collections::{HashMap, HashSet};

use alang_syntax::Type as SType;

use crate::ty::{Scheme, TvId, Tvs, Ty, letter_name};

/// Assigns stable letters to unbound variables. One `Namer` per printed message, so that related
/// types (expected and actual, say) use the same names.
#[derive(Debug, Default)]
pub struct Namer {
    names: HashMap<TvId, String>,
    used: HashSet<String>,
}

impl Namer {
    pub fn new() -> Self {
        Self::default()
    }

    /// Marks `name` as taken (skolem and scheme-variable names).
    pub fn reserve(&mut self, name: &str) {
        self.used.insert(name.to_string());
    }

    fn var_name(&mut self, v: TvId) -> String {
        if let Some(n) = self.names.get(&v) {
            return n.clone();
        }
        let name = (0..)
            .map(letter_name)
            .find(|n| !self.used.contains(n))
            .expect("infinitely many names");
        self.used.insert(name.clone());
        self.names.insert(v, name.clone());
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
        reserve_skolems(&t, namer);
        surface_of(&t, namer, &[])
    }

    /// Texts of two types printed with shared variable names, for expected/actual pairs.
    pub fn show_pair(&self, a: &Ty, b: &Ty) -> (String, String) {
        let (a, b) = (self.zonk(a), self.zonk(b));
        let mut namer = Namer::new();
        reserve_skolems(&a, &mut namer);
        reserve_skolems(&b, &mut namer);
        (
            type_text(&surface_of(&a, &mut namer, &[])),
            type_text(&surface_of(&b, &mut namer, &[])),
        )
    }
}

impl Scheme {
    pub fn to_surface(&self) -> SType {
        let names: Vec<String> = self.vars.iter().map(|v| v.name.clone()).collect();
        let mut namer = Namer::new();
        for n in &names {
            namer.reserve(n);
        }
        reserve_skolems(&self.ty, &mut namer);
        let body = surface_of(&self.ty, &mut namer, &names);
        if names.is_empty() {
            body
        } else {
            SType::Forall(names, Box::new(body))
        }
    }
}

fn reserve_skolems(t: &Ty, namer: &mut Namer) {
    match t {
        Ty::Skolem(_, n) => namer.reserve(n),
        Ty::Con(_, xs) => xs.iter().for_each(|x| reserve_skolems(x, namer)),
        Ty::Fun(a, r) => {
            reserve_skolems(a, namer);
            reserve_skolems(r, namer);
        }
        Ty::Var(_) | Ty::Gen(_) => {}
    }
}

/// `t` must be zonked. `gen_names[i]` names `Gen(i)`.
fn surface_of(t: &Ty, namer: &mut Namer, gen_names: &[String]) -> SType {
    match t {
        Ty::Var(v) => SType::Var(namer.var_name(*v)),
        Ty::Skolem(_, n) => SType::Var(n.clone()),
        Ty::Gen(i) => SType::Var(gen_names[*i as usize].clone()),
        Ty::Con(n, xs) => SType::Con(
            n.clone(),
            xs.iter().map(|x| surface_of(x, namer, gen_names)).collect(),
        ),
        Ty::Fun(..) => {
            let mut args = Vec::new();
            let mut cur = t;
            while let Ty::Fun(a, r) = cur {
                args.push(surface_of(a, namer, gen_names));
                cur = r;
            }
            SType::Fun(args, Box::new(surface_of(cur, namer, gen_names)))
        }
    }
}
