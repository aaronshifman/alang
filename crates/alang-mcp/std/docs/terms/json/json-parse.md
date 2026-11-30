## #1 2026-11-25T00:00:00Z @78cd19f26c4f95c8d32d69b9553cc2783777a14badeeed5bbcf83a3f37cedd48.0
`(json-parse s)`: the JSON value (RFC 8259) that s holds, or `(Err (JsonError offset reason))`, offset being the byte offset in s where the problem was found. Space, \t, \n and \r may surround any value or token; anything else after the value is "trailing characters". Objects keep their key order and duplicate keys (json-get reads the last). json-parse is total: every text gives Ok or Err.

Numbers (S5-2): an integer that fits in 63 bits is JInt; every other number is JFloat, correctly rounded. So `1.0`, `5.0` and `1e2` are JFloats, and json-int gives (None) for them: read numbers with json-float, which takes both. An integer outside 63 bits, such as a large u64 ID, becomes a rounded JFloat (`4611686018427387904` is 4.611686018427388e18). `-0` is `(JInt 0)`; write `-0.0` for negative zero. An underflow reads as 0.0 (`1e-400`); a number too large for a Float (`1e400`) is "number out of range".

Strings: every escape is decoded, a \u surrogate pair included; a lone surrogate, a bad escape and a raw control char below 0x20 are errors.

Refused: NaN, Infinity, comments, trailing commas, single quotes, a leading `+` or `.`, and a leading byte order mark (U+FEFF).

Limits: at most 512 arrays and objects may be open at once; the 513th `[` or `{` is "nesting deeper than 512", at its offset. Steps are linear in the text: 1,800 objects of 9 values (112 kB) parse in about 5.1M eval steps, so about 3,400 such objects (214 kB) fit one call within the default budget; long plain strings cost about 16 steps a byte (300 kB in about 4.8M); an escape such as \n about 75 (about 125 after a plain char), and a \u escape about 300.

Reasons: unexpected end of input (also for a text that stops inside true, false or null), unexpected character, trailing characters, bad number, number out of range, unterminated string, control character in string, bad escape, bad \u escape, lone surrogate, expected ',' or ']', expected ',' or '}', expected ':', expected a string key, nesting deeper than 512.
