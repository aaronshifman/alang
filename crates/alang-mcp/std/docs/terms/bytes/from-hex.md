## #1 2026-11-25T00:00:00Z @1a2549f8424da29d655e0e6f265a475ae059308fdd03e19522d330612276a76b.0
The Bytes a hex string spells, upper or lower case: (from-hex "00FFab") is (Some #x"00ffab"). (None) for an odd length, whitespace or any char that is not a hex digit (non-ASCII chars included). (to-hex b) of the result is the input lowercased.
