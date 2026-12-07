//! Type checking for alang: Hindley–Milner inference with let-polymorphism, algebraic data types,
//! and the built-in first-order constraint used by the structural built-ins.

// See alang-syntax: diagnostics are returned by value on purpose.
#![allow(clippy::result_large_err)]

mod annot;
mod builtins;
mod core;
mod data;
mod effdecl;
mod effects;
mod env;
mod errors;
mod exhaust;
mod finalize;
mod handle;
mod holes;
mod infer;
mod instance;
mod laws;
mod prelude;
mod print;
mod program;
mod property;
mod refines;
mod suggest;
mod total;
mod ty;
mod unify;
mod via;

pub use annot::{
    Annotation, Holes, VarKind, annotation, annotation_scheme, convert_type, var_kinds,
};
pub use builtins::{BUILTINS, SENDABLE, STRUCTURAL, TASK_ROWS, builtin_schemes};
pub use core::{CPat, Core, CoreArm, LocalId, RecBinding};
pub use data::{check_data_batch, mark_negative};
pub use effdecl::{check_effect_batch, op_scheme};
pub use effects::{
    Labels, RowLabels, core_reads_function, heap_read_elem, holds_mutable, may_be_function,
    property_effects, reads_function, strip_div, user_spine_labels,
};
pub use env::{BUILTIN_TYPES, CtorInfo, DataInfo, EffectInfo, Env, OPAQUE_TYPES, OpInfo, TypeInfo};
pub use holes::{Candidate, CandidateHead, HoleReport};
pub use instance::{Opacity, SHAPE_NODES, Shape};
pub use laws::{Conformed, check_effect_law, elaborate_conformance, law_root};
pub use prelude::{PRELUDE, PRELUDE_NET, PRELUDE_TLS};
pub use print::{Namer, type_text};
pub use program::{
    Checked, CheckedDef, Refused, ViaChecks, Watched, check_expr, check_expr_at,
    check_expr_watching, check_program, check_program_watching, check_program_with,
};
pub use property::{Sizes, ctor_fields, generatable, ints, no_generate_via_hint, property_params};
pub use refines::{Position, Refined, elaborate_refines};
pub use suggest::{edit_distance, suggest};
pub use ty::{
    LocalMark, Scheme, SchemeVar, TvId, Tvs, Ty, ULabel, letter_name, subst_gen, subst_scheme,
};
pub use unify::{ConInfo, UnifyError};
pub use via::{ViaRole, attach_via_ctors, check_via, check_via_role, mentions_type, via_home};
