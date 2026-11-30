## #1 2026-11-25T00:00:00Z @784184ea7142818c0a26cf10afcca0cc575b072c9bf7665c86c689b185aae885.0
io-shell: write-file of (std.string.unlines xs): every line followed by \n, so the file ends in \n unless xs is Nil (then the file is empty). Creates or truncates the file; read-lines gives xs back when no line contains \n or ends with \r. The parent directory must exist.
