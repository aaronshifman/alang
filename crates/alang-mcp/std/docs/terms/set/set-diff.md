## #1 2026-11-25T00:00:00Z @c0ed019144d74da58b8d297a318e4676b4a54ae78fb04cce57b9154f07b6f071.0
(set-diff a b) walks b, removing each of its m elements from a: O(m log n), so it is cheapest when b is small.
