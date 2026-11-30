(namespace heap)
(law ops-stay-valid (fn (xs ys k) (if (valid-all (fn (a b) (compare a b)) xs ys (bit-and k 7)) (valid-all (fn (a b) (compare b a)) xs ys (bit-and k 7)) false)))
