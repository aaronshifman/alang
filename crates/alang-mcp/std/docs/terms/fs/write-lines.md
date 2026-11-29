## #1 2026-11-25T00:00:00Z @43f38e116871d60a54aca2f8a97f59ce178c1db79ea6dd324b7b19fe83ce8bd3.0
io-shell: write-file of (std.string.unlines xs): every line followed by \n, so the file ends in \n unless xs is Nil (then the file is empty). Creates or truncates the file; read-lines gives xs back when no line contains \n or ends with \r. The parent directory must exist.
