//! Surface syntax for alang: canonical S-expressions, the surface AST, and structured diagnostics.

mod diag;
mod path;

pub use diag::Diagnostic;
pub use path::AstPath;
