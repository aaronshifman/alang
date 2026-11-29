## #1 2026-11-25T00:00:00Z @6892b1b0bb480ae5fe4c3f335806a496ed073165ebd2549c639cb69009c3593f.0
Returns a byte offset (like string-length, string-char-at and substring), not a char index: (string-find "héllo" "l") is (Some 3). The offset is always a char boundary, so (substring i (+ i (string-length needle)) s) is safe.
