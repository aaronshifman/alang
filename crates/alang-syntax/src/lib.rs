//! Surface syntax for alang: canonical S-expressions, the surface AST, and structured diagnostics.

// Diagnostics are built only on the error path and are returned by value on purpose: every phase
// uses `Result<_, Diagnostic>`, and boxing them would add noise without a measurable benefit.
#![allow(clippy::result_large_err)]

mod diag;
mod path;

pub use diag::{Diagnostic, EditFix, Fix, PatchFix, Repair};
pub use path::AstPath;

mod sexpr;

pub use sexpr::{Sexpr, bytes_text, format_float};

mod floattext;

pub use floattext::parse_float_text;
mod reader;

pub use reader::{HoleSpan, MAX_DEPTH, hole_spans, is_valid_symbol, read_all};

mod ast;
mod convert;
mod holes;
mod names;

pub use names::{last_segment, namespace_of, owner, qualify, segments, transitive, visible};

pub use ast::*;
pub use convert::{
    INT_MAX, INT_MIN, KEYWORDS, assume_from, expr_from, form_from, is_ctor_name, is_type_var,
    is_var_name, parse_batch, parse_eval, parse_expr, parse_forms, parse_program, parse_type,
    pattern_from, refines_from, toplevel_from, type_from,
};
pub use holes::{has_hole_segment, hole_label, holes_in, is_hole_token, number_holes};
mod spans;
mod steps;

pub use spans::{Located, locate_paths, locate_paths_in_expr, locate_update_paths};

pub use steps::{BadStep, expr_at_path, expr_at_path_mut, expr_steps};
mod unparse;

pub use unparse::print_program;

mod pretty;

pub use pretty::{WIDTH, pretty_form};
