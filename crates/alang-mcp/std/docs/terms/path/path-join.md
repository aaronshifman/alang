## #1 2026-11-25T00:00:00Z @351f1aaf6c3c440d0cf10091be9067370d270f6cee5e7c85dc1b2ebc9c41738e.0
(path-join a b): b when b is absolute (starts with /), b when a is "", a when b is "", a ++ b when a ends in /, else a ++ "/" ++ b. It does not normalize: (path-join "a/" "./b") is "a/./b"; use path-normalize for that.
