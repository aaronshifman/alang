## #1 2026-11-25T00:00:00Z @b2ad1906da2f506fa1de18953198042f4c17cec4b244d65008e82980cb5dbf00.0
(take-exact b n) is (Some (Pair first rest)) with first the first n bytes of b, when 0 <= n <= (bytes-length b); None when b is shorter than n or n < 0. reader-exact's step.
