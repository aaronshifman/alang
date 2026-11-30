## #1 2026-11-25T00:00:00Z @d84b00b1c613f546de578646064e2766317cfb0455c6fa76a58a024f483fcc8e.0
(take-exact n b) is (Some (Pair first rest)) with first the first n bytes of b, when 0 <= n <= (bytes-length b); None when b is shorter than n or n < 0. reader-exact's step.
