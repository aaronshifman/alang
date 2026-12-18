(namespace random)
(law buckets-are-even
  (fn (s)
    (match (tally (random-from-seed s) 1000)
      ((Tally a b c d _)
        (all (fn (n) (if (<= 168 n) (<= n 332) false))
          (Cons a (Cons b (Cons c (Cons d (Nil))))))))))
