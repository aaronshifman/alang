## #1 2026-11-25T00:00:00Z @e631acbe21a3803638ddc959989b177efdb45d1a16be31554b96f8bb21732a82.0
io-shell: append-file of (std.string.unlines xs): every line followed by \n, appended to the file (created if missing). Appending to a file that does not end in \n joins its last line with the first new one.
