## #1 2026-11-25T00:00:00Z @69aed86f67148741634255dbd7c09527e1dd479d41b082256573bb8e1c9a8819.0
(take-exact n b) is (Some (Pair first rest)) with first the first n bytes of b, when 0 <= n <= (bytes-length b); None when b is shorter than n or n < 0. reader-exact's step.
