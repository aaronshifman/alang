## #1 2026-11-25T00:00:00Z @eda64abfd2650f362b3a8d39ece724e271e9b5c5959fe8f5a79000af098f5b0c.0
Lowercase hex, two digits per byte: (to-hex #x"00ff10") is "00ff10". It costs about 50 eval steps a byte, and from-hex about 80, so 64 KiB there and back takes about 8.6M of the default 10M. exn comes from the slicing builtins; these never raise on any input.
