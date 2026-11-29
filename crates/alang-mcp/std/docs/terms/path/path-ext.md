## #1 2026-11-25T00:00:00Z @34d82749dd4bdeef6e382c024578db6405cbe4838dcd522c7d7a37ebfe0be993.0
The text after the last . of path-name, without the dot, when there is one: (path-ext "a.tar.gz") is (Some "gz"). (None) for no dot, a dot as the name's first char only (".bashrc"), or a trailing dot ("a."); "." and ".." have none. (path-ext "..x") is (Some "x"): its last dot is not the first char.
