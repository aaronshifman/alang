## #1 2026-11-25T00:00:00Z @f7aefbe1a37086318c2c6c429831b92ff6fa6bb4c2323a885f20e7cb92531ac2.0
(take-exact b n) is (Some (Pair first rest)) with first the first n bytes of b, when 0 <= n <= (bytes-length b); None when b is shorter than n or n < 0. reader-exact's step.
