//! Effect labels (V3). Rows themselves are `Ty::Row`; this is the label set.

use std::fmt;

/// A set of built-in effect labels.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct Labels(u8);

impl Labels {
    pub const EMPTY: Labels = Labels(0);
    pub const IO: Labels = Labels(1);
    pub const ST: Labels = Labels(2);
    pub const EXN: Labels = Labels(4);
    pub const DIV: Labels = Labels(8);
    pub const ASYNC: Labels = Labels(16);
    pub const ALL: Labels = Labels(31);

    /// Every label with its name, in canonical order (printing and hashing).
    pub const NAMED: [(&'static str, Labels); 5] = [
        ("io", Labels::IO),
        ("st", Labels::ST),
        ("exn", Labels::EXN),
        ("div", Labels::DIV),
        ("async", Labels::ASYNC),
    ];

    pub fn from_name(name: &str) -> Option<Labels> {
        Self::NAMED
            .iter()
            .find(|(n, _)| *n == name)
            .map(|(_, l)| *l)
    }

    /// The names of the labels in the set, in canonical order.
    pub fn names(self) -> Vec<&'static str> {
        Self::NAMED
            .iter()
            .filter(|(_, l)| self.contains(*l))
            .map(|(n, _)| *n)
            .collect()
    }

    pub fn union(self, other: Labels) -> Labels {
        Labels(self.0 | other.0)
    }

    pub fn minus(self, other: Labels) -> Labels {
        Labels(self.0 & !other.0)
    }

    /// Whether every label of `other` is in `self`.
    pub fn contains(self, other: Labels) -> bool {
        self.0 & other.0 == other.0
    }

    pub fn is_empty(self) -> bool {
        self.0 == 0
    }
}

impl fmt::Display for Labels {
    /// `[io exn]`, or `[]`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}]", self.names().join(" "))
    }
}
