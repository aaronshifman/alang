## #1 2026-11-25T00:00:00Z @30ba91a10488f7472f6c3bb67fbbbba7b521fcf8815066db55db90447a07b71b.0
The text after the last . of path-name, without the dot, when there is one: (path-ext "a.tar.gz") is (Some "gz"). (None) for no dot, a dot as the name's first char only (".bashrc"), or a trailing dot ("a."); "." and ".." have none. (path-ext "..x") is (Some "x"): its last dot is not the first char.
