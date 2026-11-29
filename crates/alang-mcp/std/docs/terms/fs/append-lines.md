## #1 2026-11-25T00:00:00Z @fe1ee75e7f5d14805f606d80d2c8cb4ce841f7d1a961697cee921bcf2957336c.0
io-shell: append-file of (std.string.unlines xs): every line followed by \n, appended to the file (created if missing). Appending to a file that does not end in \n joins its last line with the first new one.
