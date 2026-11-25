## #1 2026-11-25T00:00:00Z @f00337343ec5f4dbb6eff9e7c0cd3dc3f99dce59e02bf3df104e37e9c7719689.0
io-shell: write-file of (std.string.unlines xs): every line followed by \n, so the file ends in \n unless xs is Nil (then the file is empty). Creates or truncates the file; read-lines gives xs back when no line contains \n or ends with \r. The parent directory must exist.
