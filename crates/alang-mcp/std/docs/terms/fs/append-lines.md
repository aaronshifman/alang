## #1 2026-11-25T00:00:00Z @9c16b20837d9374ca2f0169c663e55d42e3ade1f9e8839470b81a9d948571d9c.0
io-shell: append-file of (std.string.unlines xs): every line followed by \n, appended to the file (created if missing). Appending to a file that does not end in \n joins its last line with the first new one.
