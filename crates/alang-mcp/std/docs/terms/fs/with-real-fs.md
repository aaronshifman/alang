## #1 2026-11-25T00:00:00Z @bf51204317870aa7e43aed5532d9434562b206750f86c0fd4bb7a3c746eb89ed.0
io-shell: runs (th) with Fs handled by the file builtins: read-file, read-file-bytes, write-file, write-file-bytes, append-file, file-info, and list-dir with its names sorted (sort). Use it at a program's edge: (with-real-fs (fn () (write-lines xs "out.txt"))).
