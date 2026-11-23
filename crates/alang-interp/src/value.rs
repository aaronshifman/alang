//! Words: the uniform 64-bit value representation.
//! - low bit 1: an Int, 63-bit two's complement in the upper 63 bits;
//! - low bits 10: another immediate, its kind in bits 2–4, its payload from bit 5;
//! - low bits 000: a pointer (in the interpreter, a heap index shifted left by 3).

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Word(pub u64);

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Decoded {
    Int(i64),
    Char(char),
    Bool(bool),
    Unit,
    /// A nullary constructor.
    Ctor(u32),
    Ptr(usize),
}

const K_CHAR: u64 = 0;
const K_BOOL: u64 = 1;
const K_UNIT: u64 = 2;
const K_CTOR: u64 = 3;

impl Word {
    pub const UNIT: Word = Word((K_UNIT << 2) | 0b10);

    /// Wraps to 63 bits.
    pub fn int(n: i64) -> Word {
        Word(((n as u64) << 1) | 1)
    }

    fn imm(kind: u64, payload: u64) -> Word {
        Word((payload << 5) | (kind << 2) | 0b10)
    }

    pub fn char(c: char) -> Word {
        Word::imm(K_CHAR, c as u64)
    }

    pub fn bool(b: bool) -> Word {
        Word::imm(K_BOOL, b as u64)
    }

    pub fn ctor(id: u32) -> Word {
        Word::imm(K_CTOR, id as u64)
    }

    pub fn ptr(index: usize) -> Word {
        Word((index as u64) << 3)
    }

    pub fn decode(self) -> Decoded {
        let w = self.0;
        if w & 1 == 1 {
            return Decoded::Int((w as i64) >> 1);
        }
        if w & 0b10 == 0 {
            return Decoded::Ptr((w >> 3) as usize);
        }
        let payload = w >> 5;
        match (w >> 2) & 0b111 {
            K_CHAR => Decoded::Char(
                char::from_u32(payload as u32).expect("a char word holds a scalar value"),
            ),
            K_BOOL => Decoded::Bool(payload != 0),
            K_UNIT => Decoded::Unit,
            K_CTOR => Decoded::Ctor(payload as u32),
            k => panic!("unknown immediate kind {k}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alang_syntax::{INT_MAX, INT_MIN};

    #[test]
    fn round_trips_and_wraps() {
        for n in [0, 1, -1, INT_MAX, INT_MIN, 42] {
            assert_eq!(Word::int(n).decode(), Decoded::Int(n));
        }
        assert_eq!(
            Word::int(INT_MAX.wrapping_add(1)).decode(),
            Decoded::Int(INT_MIN)
        );
        assert_eq!(Word::char('é').decode(), Decoded::Char('é'));
        assert_eq!(Word::bool(true).decode(), Decoded::Bool(true));
        assert_eq!(Word::UNIT.decode(), Decoded::Unit);
        assert_eq!(Word::ctor(7).decode(), Decoded::Ctor(7));
        assert_eq!(Word::ptr(12).decode(), Decoded::Ptr(12));
        assert_ne!(Word::ctor(0), Word::char('\0'));
    }
}
