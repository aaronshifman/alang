## #1 2026-11-25T00:00:00Z @f906fa0c991465be19c3782037faed956b9cb7fe90c7e3bfe0cdb7ac9b93d2e9.0
Returns a byte offset (like string-length, string-char-at and substring), not a char index: (string-find "héllo" "l") is (Some 3). The offset is always a char boundary, so (substring s i (+ i (string-length needle))) is safe.
