## #1 2026-11-25T00:00:00Z @1df598de2bcc20ea2906b958c95b6c39f5f01d09787752de2d8bf9cb9fdabdf5.0
A later pair for the same key wins: (map-from-list (Cons (Pair 1 "a") (Cons (Pair 1 "b") (Nil)))) binds 1 to "b". O(n log n).
