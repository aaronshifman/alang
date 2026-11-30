## #1 2026-11-25T00:00:00Z @28054dfb6a6d9eab5b9a0786474e39a9fac69886db6e6beba952ad334cc1b295.0
Returns a byte offset (like string-length, string-char-at and substring), not a char index: (string-find "l" "héllo") is (Some 3). The offset is always a char boundary, so (substring i (+ i (string-length needle)) s) is safe. Other languages call this index-of: (string-find needle s).
