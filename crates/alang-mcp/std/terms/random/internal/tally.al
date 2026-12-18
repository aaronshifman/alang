(namespace random.internal)
(def tally : (-> Gen Int (! [exn] Tally))
  (fn (g k)
    (fold
      (fn (t _)
        (match t
          ((Tally _ _ _ _ h)
            (match (random-int 0 3 h) ((Pair x h2) (bump t x h2))))))
      (Tally 0 0 0 0 g)
      (range 0 k))))
