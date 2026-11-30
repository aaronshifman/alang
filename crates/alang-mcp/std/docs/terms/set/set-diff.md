## #1 2026-11-25T00:00:00Z @2a7de50be96104d31779debf9576de17dee8c5f495fc8c9429d5782c9cea5e5a.0
(set-diff a b) walks b, removing each of its m elements from a: O(m log n), so it is cheapest when b is small.
