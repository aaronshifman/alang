//! Surface syntax for alang: canonical S-expressions, the surface AST, and structured diagnostics.

mod diag;
mod path;

pub use diag::Diagnostic;
pub use path::AstPath;

mod sexpr;

pub use sexpr::Sexpr;
mod reader;

pub use reader::{is_valid_symbol, read_all};
