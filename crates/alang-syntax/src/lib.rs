//! Surface syntax for alang: canonical S-expressions, the surface AST, and structured diagnostics.

mod diag;
mod path;

pub use diag::Diagnostic;
pub use path::AstPath;

mod sexpr;

pub use sexpr::Sexpr;
mod reader;

pub use reader::{is_valid_symbol, read_all};

mod ast;
mod convert;

pub use ast::*;
pub use convert::{
    INT_MAX, INT_MIN, KEYWORDS, expr_from, is_ctor_name, is_var_name, parse_expr, parse_program,
    pattern_from, toplevel_from, type_from,
};
mod unparse;

pub use unparse::print_program;
