## #1 2026-11-25T00:00:00Z @32c6f1cdb649fd9fee720edde2c0a518a09653d79a0dd18af4498a3f644b3991.0
(windows n xs) is every run of n consecutive elements, in order: (length xs) - n + 1 of them. (Nil) when n < 1 or n > (length xs); unlike chunks, n < 1 does not count as 1. O(n * length).
