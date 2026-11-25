## #1 2026-11-25T00:00:00Z @b79c848d20cac2efb2a3f77c7a839eafc2fdb39681a60ea1e20140e115a7e35e.0
(path-join a b): b when b is absolute (starts with /), b when a is "", a when b is "", a ++ b when a ends in /, else a ++ "/" ++ b. It does not normalize: (path-join "a/" "./b") is "a/./b"; use path-normalize for that.
