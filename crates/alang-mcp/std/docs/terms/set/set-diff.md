## #1 2026-11-25T00:00:00Z @e74c7cdfe9d1693586731ea40b11ccfe0bbd2d1a6a96dd898f99c610702e3f03.0
(set-diff a b) walks b, removing each of its m elements from a: O(m log n), so it is cheapest when b is small.
