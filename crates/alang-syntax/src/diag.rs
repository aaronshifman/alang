//! Structured diagnostics. Every error alang reports is a `Diagnostic` with a stable,
//! phase-namespaced `code` (`parse.*`, `type.*`, `store.*`, ...).

use serde::Serialize;

use crate::path::AstPath;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Diagnostic {
    pub code: String,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub offset: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expected: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub actual: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub hint: Option<String>,
}

impl Diagnostic {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Diagnostic {
            code: code.into(),
            message: message.into(),
            path: None,
            offset: None,
            expected: None,
            actual: None,
            hint: None,
        }
    }

    pub fn at_path(mut self, path: &AstPath) -> Self {
        self.path = Some(path.to_string());
        self
    }

    pub fn at_offset(mut self, offset: usize) -> Self {
        self.offset = Some(offset);
        self
    }

    pub fn expected(mut self, s: impl Into<String>) -> Self {
        self.expected = Some(s.into());
        self
    }

    pub fn actual(mut self, s: impl Into<String>) -> Self {
        self.actual = Some(s.into());
        self
    }

    pub fn hint(mut self, s: impl Into<String>) -> Self {
        self.hint = Some(s.into());
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn serializes_only_present_fields() {
        let d = Diagnostic::new("type.mismatch", "types differ")
            .at_path(&AstPath::root("f").child("body"))
            .expected("Int")
            .actual("Bool");
        let json = serde_json::to_value(&d).unwrap();
        assert_eq!(
            json,
            serde_json::json!({
                "code": "type.mismatch",
                "message": "types differ",
                "path": "f/body",
                "expected": "Int",
                "actual": "Bool"
            })
        );
    }

    #[test]
    fn offset_and_hint_are_recorded() {
        let d = Diagnostic::new("parse.unbalanced", "unexpected ')'")
            .at_offset(7)
            .hint("remove it");
        assert_eq!(d.offset, Some(7));
        assert_eq!(d.hint.as_deref(), Some("remove it"));
        assert_eq!(d.path, None);
    }
}
