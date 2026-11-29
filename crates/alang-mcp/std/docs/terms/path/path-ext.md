## #1 2026-11-25T00:00:00Z @afe8967140b71c84782c1b9c5fdb59e8ec880f4ab07b993387a8f46e6a0a3c3f.0
The text after the last . of path-name, without the dot, when there is one: (path-ext "a.tar.gz") is (Some "gz"). (None) for no dot, a dot as the name's first char only (".bashrc"), or a trailing dot ("a."); "." and ".." have none. (path-ext "..x") is (Some "x"): its last dot is not the first char.
