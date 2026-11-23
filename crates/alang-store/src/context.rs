//! What evaluation needs from the codebase: a checker environment and a resolver from one load.

use std::collections::HashMap;

use alang_syntax::Diagnostic;
use alang_types::{CheckedDef, Env};

use crate::batch::Resolve;
use crate::convert::Ctx;
use crate::db::internal;
use crate::hir::HDef;
use crate::view::View;

/// The current namespace, loaded once. An expression checked against `env()` and converted with
/// `convert` sees every name exactly as the checker did.
pub struct EvalContext {
    view: View,
}

impl EvalContext {
    pub(crate) fn new(view: View) -> Self {
        EvalContext { view }
    }

    pub fn env(&self) -> &Env {
        &self.view.env
    }

    pub fn resolver(&self) -> &dyn Resolve {
        &self.view
    }

    /// Converts an expression checked against `env()` (an anonymous, non-recursive definition)
    /// to the hashed IR.
    pub fn convert(&self, d: &CheckedDef) -> Result<HDef, Diagnostic> {
        let none = HashMap::new();
        let ctx = Ctx {
            data_local: &[],
            term_local: &[],
            data: &none,
            terms: &none,
            external: &self.view,
        };
        ctx.def(d)
            .map_err(|e| internal(format!("cannot convert the expression: {e:?}")))
    }
}
