## #1 2026-11-25T00:00:00Z @840e6b03ef8c7efdd7176321256d62a42e958710cb269054d73d473948be2f64.0
The text after the last . of path-name, without the dot, when there is one: (path-ext "a.tar.gz") is (Some "gz"). (None) for no dot, a dot as the name's first char only (".bashrc"), or a trailing dot ("a."); "." and ".." have none. (path-ext "..x") is (Some "x"): its last dot is not the first char.
