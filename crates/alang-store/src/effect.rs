//! Effects in the store (H11): each effect is its own group of one member, hashed under the
//! domain `alang-effect\0`.

use alang_syntax::namespace_of;
use alang_types::EffectInfo;

use crate::batch::HashError;
use crate::convert::{Ctx, relative};
use crate::encode::encode_effect;
use crate::hash::Hash;
use crate::hir::{HEffect, HOp};

/// An effect's hashed form. Operation names are relative to the effect's namespace, as
/// constructor names are, so where an effect lives doesn't change its hash.
pub(crate) fn effect_to_hir(ctx: &Ctx, info: &EffectInfo) -> Result<HEffect, HashError> {
    let ns = namespace_of(&info.name);
    let ops = info
        .ops
        .iter()
        .map(|o| {
            Ok(HOp {
                name: relative(ns, &o.name),
                params: ctx.tys(&o.params)?,
                result: ctx.ty(&o.result)?,
            })
        })
        .collect::<Result<Vec<_>, HashError>>()?;
    Ok(HEffect {
        params: info.params.len() as u32,
        ops,
    })
}

/// An effect's hash and group bytes. Its one member is index 0.
pub fn hash_effect(e: &HEffect) -> (Hash, Vec<u8>) {
    let bytes = encode_effect(e);
    (Hash::of(&bytes), bytes)
}
