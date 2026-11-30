## #1 2026-11-25T00:00:00Z @3a42ed0b50a72897c435e2ce6dde9c2193d7de629328b665cc8d7e70100cdaeb.0
Returns a byte offset (like string-length, string-char-at and substring), not a char index: (string-find "l" "héllo") is (Some 3). The offset is always a char boundary, so (substring i (+ i (string-length needle)) s) is safe.
