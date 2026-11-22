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
pub use convert::{INT_MAX, INT_MIN, KEYWORDS, is_ctor_name, is_var_name, type_from};
