## #1 2026-11-25T00:00:00Z @4b72f173a7337b7df136d874cf3b8ba4a2fa6eaa47112cdfc60d4a816e554371.0
(path-join a b): b when b is absolute (starts with /), b when a is "", a when b is "", a ++ b when a ends in /, else a ++ "/" ++ b. It does not normalize: (path-join "a/" "./b") is "a/./b"; use path-normalize for that.
