## #1 2026-11-25T00:00:00Z @15349b63e23f7b90a2b6ac8fe7898c2f5b5dd6eccd86bb4458ded8f7b1a6ea8e.0
The text after the last . of path-name, without the dot, when there is one: (path-ext "a.tar.gz") is (Some "gz"). (None) for no dot, a dot as the name's first char only (".bashrc"), or a trailing dot ("a."); "." and ".." have none. (path-ext "..x") is (Some "x"): its last dot is not the first char.
