//! The program-wide constructor table.

use std::collections::{BTreeMap, HashMap};

use alang_store::{HData, Hash, TyRef};

use crate::LowerError;
use crate::ir::{CtorId, CtorInfo, Program};

/// Ids are assigned in (group hash, member, constructor index) order, so each type's ids are
/// contiguous and follow declaration order. `compare` therefore orders constructors by
/// declaration. A table extended with `add` keeps this within each type; the types it adds come
/// after the existing ones.
pub struct Ctors {
    pub infos: Vec<CtorInfo>,
    /// See `Program::prelude`.
    pub prelude: Vec<CtorId>,
    types: HashMap<(Hash, u32), Vec<CtorId>>,
}

impl Ctors {
    /// Ids follow (group hash, member, constructor index) order, except that the prelude's
    /// group comes last, so user constructor ids don't depend on it.
    pub fn new(data: &BTreeMap<Hash, Vec<HData>>) -> Ctors {
        let mut c = Ctors {
            infos: Vec::new(),
            prelude: Vec::new(),
            types: HashMap::new(),
        };
        c.add(data);
        c
    }

    /// The table `p` was lowered with. A `Program` does not record types without
    /// constructors; `add` gives them their (empty) entry again.
    pub fn from_program(p: &Program) -> Ctors {
        let mut types: HashMap<(Hash, u32), Vec<CtorId>> = HashMap::new();
        for (id, c) in p.ctors.iter().enumerate() {
            types.entry(c.ty).or_default().push(id as CtorId);
        }
        Ctors {
            infos: p.ctors.clone(),
            prelude: p.prelude.clone(),
            types,
        }
    }

    /// Appends ids for the types of `data` not yet in the table, after every existing id, in
    /// `new`'s order (the prelude's groups last: main, then net, then tls), each type's
    /// contiguous and in declaration order. Existing ids never change.
    pub fn add(&mut self, data: &BTreeMap<Hash, Vec<HData>>) {
        let ph = alang_store::prelude_hash();
        let nph = alang_store::net_prelude_hash();
        let tph = alang_store::tls_prelude_hash();
        let ordered = data
            .iter()
            .filter(|(h, _)| **h != ph && **h != nph && **h != tph)
            .chain(data.get_key_value(&ph))
            .chain(data.get_key_value(&nph))
            .chain(data.get_key_value(&tph));
        for (h, group) in ordered {
            for (i, d) in group.iter().enumerate() {
                if self.types.contains_key(&(*h, i as u32)) {
                    continue;
                }
                let mut ids = Vec::new();
                for k in &d.ctors {
                    ids.push(self.infos.len() as CtorId);
                    self.infos.push(CtorInfo {
                        ty: (*h, i as u32),
                        name: k.name.clone(),
                        arity: k.fields.len() as u32,
                    });
                }
                self.types.insert((*h, i as u32), ids);
            }
        }
        // Empty only when the prelude groups are absent (hand-built tests); the store builds the
        // groups from the same tables, so a missing name is an internal invariant failure.
        if self.prelude.is_empty()
            && data.contains_key(&ph)
            && data.contains_key(&nph)
            && data.contains_key(&tph)
        {
            let infos = &self.infos;
            self.prelude = crate::PRELUDE_CTORS
                .iter()
                .map(|n| {
                    infos
                        .iter()
                        .position(|c| [ph, nph, tph].contains(&c.ty.0) && c.name == *n)
                        .map(|i| i as CtorId)
                        .unwrap_or_else(|| panic!("the prelude group has no constructor {n}"))
                })
                .collect();
        }
    }

    /// The ids of every constructor of `ty`, in declaration order.
    pub fn of_type(&self, ty: &TyRef) -> Result<&[CtorId], LowerError> {
        let TyRef::Data { group, index } = ty else {
            return Err(LowerError::Internal(format!(
                "a constructor of the non-data type {ty:?}"
            )));
        };
        self.types
            .get(&(*group, *index))
            .map(Vec::as_slice)
            .ok_or_else(|| LowerError::Internal("a data type was not collected".into()))
    }

    pub fn id(&self, ty: &TyRef, index: u32) -> Result<CtorId, LowerError> {
        self.of_type(ty)?
            .get(index as usize)
            .copied()
            .ok_or_else(|| LowerError::Internal(format!("constructor {index} is out of range")))
    }
}
