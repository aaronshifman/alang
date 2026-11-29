## #1 2026-11-25T00:00:00Z @389c46a723c69c12fe9484c9b3523d1692ba20761e78c4963bfbbab39f039431.0
Accepts exactly: an optional -, then one or more ASCII digits 0-9 (leading zeros allowed). No +, no spaces (trim first), no other digits. A value outside the 63-bit range, -4611686018427387904 to 4611686018427387903, is (None) rather than wrapping.
