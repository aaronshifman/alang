//! Structured diagnostics. Every error alang reports is a `Diagnostic` with a stable,
//! phase-namespaced `code` (`parse.*`, `type.*`, `store.*`, ...).

use serde::{Deserialize, Serialize};

use crate::path::AstPath;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub code: String,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub offset: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub column: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expected: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub actual: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub hint: Option<String>,
    /// Boxed, like `repair`: `Result<_, Diagnostic>` is returned through deep recursion (the
    /// converter nests up to `MAX_DEPTH`), so the struct must stay small.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fix: Option<Box<Fix>>,
    /// The checker's repair, for the store to turn into `fix` (W1b). Serde skips it but
    /// `PartialEq` compares it, so convert it to `fix` (or strip it) before any JSON boundary or
    /// cache; tests of checker diagnostics should compare fields, not whole structs.
    #[serde(skip)]
    pub repair: Option<Box<Repair>>,
}

/// A machine-applicable fix for a diagnostic (W1b §3): an edit to the source the agent just
/// submitted, or `patch` arguments for stored code.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Fix {
    Edit(EditFix),
    Patch(PatchFix),
}

/// Replace `length` bytes at byte `offset` of the submitted source with `replace_with`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EditFix {
    pub offset: usize,
    pub length: usize,
    pub replace_with: String,
}

/// Arguments for the `patch` tool, passable verbatim.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PatchFix {
    pub name: String,
    pub path: String,
    pub source: String,
    /// The member's full hash, `:N` for member N > 0 (replies shorten it).
    pub at: String,
}

/// What the checker knows would repair the node at the diagnostic's `path`, before the store
/// turns it into a [`Fix`] for the source it came from. Never serialized.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Repair {
    /// Replace the one symbol `from` in the node with `to` (a single did-you-mean candidate).
    Rename { from: String, to: String },
    /// Append these arm patterns, each with a hole body, to the `match` at the path.
    AddArms(Vec<String>),
}

impl Diagnostic {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Diagnostic {
            code: code.into(),
            message: message.into(),
            path: None,
            offset: None,
            line: None,
            column: None,
            expected: None,
            actual: None,
            hint: None,
            fix: None,
            repair: None,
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

    /// The 1-based line and column (counted in chars) of the error in its source.
    pub fn at_line_col(mut self, line: u32, column: u32) -> Self {
        self.line = Some(line);
        self.column = Some(column);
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

    pub fn with_fix(mut self, f: Fix) -> Self {
        self.fix = Some(Box::new(f));
        self
    }

    pub fn repair(mut self, r: Repair) -> Self {
        self.repair = Some(Box::new(r));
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
        let json = serde_json::to_value(d.at_line_col(2, 5)).unwrap();
        assert_eq!(
            (json["line"].as_u64(), json["column"].as_u64()),
            (Some(2), Some(5))
        );
    }

    #[test]
    fn a_diagnostic_has_no_fix_unless_given_one() {
        let d = Diagnostic::new("type.mismatch", "types differ");
        let json = serde_json::to_value(&d).unwrap();
        assert!(json.get("fix").is_none(), "{json}");
        assert!(json.get("repair").is_none(), "{json}");
        let back: Diagnostic = serde_json::from_value(json).unwrap();
        assert_eq!(back, d);
    }

    #[test]
    fn an_edit_fix_serializes_under_edit() {
        let d = Diagnostic::new("resolve.unknown_var", "unknown variable `lenght`").with_fix(
            Fix::Edit(EditFix {
                offset: 12,
                length: 6,
                replace_with: "length".into(),
            }),
        );
        let json = serde_json::to_value(&d).unwrap();
        assert_eq!(
            json["fix"],
            serde_json::json!({"edit": {"offset": 12, "length": 6, "replace_with": "length"}})
        );
        let back: Diagnostic = serde_json::from_value(json).unwrap();
        assert_eq!(back, d);
    }

    #[test]
    fn a_patch_fix_serializes_under_patch() {
        let f = Fix::Patch(PatchFix {
            name: "area".into(),
            path: "area/body/fn-body".into(),
            source: "(match s ((Circle r) r) ((Square _) ?))".into(),
            at: "ab".repeat(32),
        });
        let json = serde_json::to_value(&f).unwrap();
        assert_eq!(json["patch"]["name"], "area");
        assert_eq!(json["patch"]["path"], "area/body/fn-body");
        assert_eq!(
            json["patch"]["source"],
            "(match s ((Circle r) r) ((Square _) ?))"
        );
        assert_eq!(json["patch"]["at"], "ab".repeat(32));
        assert_eq!(json.as_object().unwrap().len(), 1);
        let back: Fix = serde_json::from_value(json).unwrap();
        assert_eq!(back, f);
    }

    #[test]
    fn a_repair_is_never_serialized() {
        let d =
            Diagnostic::new("resolve.unknown_var", "unknown variable `x`").repair(Repair::Rename {
                from: "x".into(),
                to: "y".into(),
            });
        assert!(d.repair.is_some());
        let json = serde_json::to_value(&d).unwrap();
        assert!(json.get("repair").is_none(), "{json}");
        let back: Diagnostic = serde_json::from_value(json).unwrap();
        assert_eq!(back.repair, None);
    }
}
