## #1 2026-11-25T00:00:00Z @7e06129dd5fa9e532f9cb7ea2f4337261947cf4c822f4702d5951dd853c1d04f.0
io-shell: write-file of (std.string.unlines xs): every line followed by \n, so the file ends in \n unless xs is Nil (then the file is empty). Creates or truncates the file; read-lines gives xs back when no line contains \n or ends with \r. The parent directory must exist.
