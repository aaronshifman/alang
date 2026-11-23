//! Content hashes (BLAKE3).

use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Hash(pub [u8; 32]);

impl Hash {
    pub fn of(bytes: &[u8]) -> Hash {
        Hash(*blake3::hash(bytes).as_bytes())
    }

    /// The first 8 hex digits, for display.
    pub fn short(&self) -> String {
        self.to_string()[..8].to_string()
    }

    pub fn from_hex(s: &str) -> Option<Hash> {
        if s.len() != 64 || !s.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f')) {
            return None;
        }
        let mut out = [0u8; 32];
        for (i, byte) in out.iter_mut().enumerate() {
            *byte = u8::from_str_radix(s.get(2 * i..2 * i + 2)?, 16).ok()?;
        }
        Some(Hash(out))
    }
}

impl fmt::Display for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for b in self.0 {
            write!(f, "{b:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.short())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hashes_are_deterministic_and_render_as_hex() {
        let a = Hash::of(b"alang");
        assert_eq!(a, Hash::of(b"alang"));
        assert_ne!(a, Hash::of(b"alang!"));
        let hex = a.to_string();
        assert_eq!(hex.len(), 64);
        assert!(
            hex.chars()
                .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
        );
        assert_eq!(Hash::from_hex(&hex), Some(a));
        assert_eq!(a.short(), hex[..8]);
        assert_eq!(format!("{a:?}"), format!("#{}", &hex[..8]));
        assert_eq!(Hash::from_hex("xyz"), None);
        assert_eq!(Hash::from_hex(&"0".repeat(63)), None);
        // Only canonical (lowercase, digit-only) hex is accepted.
        let plus = format!("+1{}", "0".repeat(62));
        assert_eq!(plus.len(), 64);
        assert_eq!(Hash::from_hex(&plus), None);
        let plus_inside = format!("00{}+f{}", "0".repeat(10), "0".repeat(50));
        assert_eq!(plus_inside.len(), 64);
        assert_eq!(Hash::from_hex(&plus_inside), None);
        let upper = hex.to_uppercase();
        assert_ne!(upper, hex, "this hash has a hex letter");
        assert_eq!(Hash::from_hex(&upper), None);
    }
}
