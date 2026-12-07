## #1 2026-11-25T00:00:00Z @1f60db087456a1a7fb508b1b54f5d79e3a135460047cf9956bf76a29f8515366.0
fs-append of (std.string.unlines xs): every line followed by \n, appended to the file (created if missing); it runs under any Fs handler (with-real-fs at a program's edge). Appending to a file that does not end in \n joins its last line with the first new one.
