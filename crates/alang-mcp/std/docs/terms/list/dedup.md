## #1 2026-11-25T00:00:00Z @ab7945e960359be1628fd44c34e9f982f43afe54aa21246037f8eeaeb3200159.0
Drops adjacent duplicates only: (dedup (Cons 1 (Cons 1 (Cons 2 (Cons 1 (Nil)))))) is (1 2 1). Each run keeps its first element. (dedup (sort xs)) gives the unique elements, or use std.set.
