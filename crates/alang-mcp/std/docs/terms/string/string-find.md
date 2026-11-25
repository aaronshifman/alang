## #1 2026-11-25T00:00:00Z @92ffcac1acc0e6d00718e30b10f484b744181bc446e1d659dea40db3b6a697c3.0
Returns a byte offset (like string-length, string-char-at and substring), not a char index: (string-find "héllo" "l") is (Some 3). The offset is always a char boundary, so (substring s i (+ i (string-length needle))) is safe.
