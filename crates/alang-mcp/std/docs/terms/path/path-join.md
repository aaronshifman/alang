## #1 2026-11-25T00:00:00Z @f3fcef93c0da50db9868ac82683fb66a0b4541775096f5dc73499be328258d31.0
(path-join a b): b when b is absolute (starts with /), b when a is "", a when b is "", a ++ b when a ends in /, else a ++ "/" ++ b. It does not normalize: (path-join "a/" "./b") is "a/./b"; use path-normalize for that.
