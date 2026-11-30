## #1 2026-11-25T00:00:00Z @28f70c29636899aba06253c8793249a080c5161205eb8307ac50dba6b4b00d2f.0
(bytes-split-at i b) is (Pair (first i bytes) (the rest)), with i clamped to 0..=(bytes-length b): a negative i gives (Pair #x"" b) and one past the end (Pair b #x""). exn comes from the slicing builtins; these never raise on any input.
