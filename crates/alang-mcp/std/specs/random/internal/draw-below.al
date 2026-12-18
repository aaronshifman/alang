(namespace random.internal)
(spec draw-below : (-> Gen Int Int Int (! [exn] (Pair Int Gen)))
  (prop at-limit
    (fn ()
      (if (eq (draw-below (random-from-seed 0) 0 10 2726381431439087027)
            (Pair 7 (random-from-seed -3523014627193176565)))
        (eq (draw-below (random-from-seed 0) 0 10 2726381431439087026)
          (Pair 9 (random-from-seed 2177342782468422678)))
        false)))
  (prop in-range
    (fn (g lo k)
      (let ((n (+ 1 (bit-and k 1023))) (a (bit-and lo 1048575)))
        (match (draw-below g a n (limit n))
          ((Pair x _) (if (<= a x) (< x (+ a n)) false))))))
  (prop redraws-keep-the-limit
    (fn ()
      (match (draw-below (random-from-seed 0) 0 10 548745861141367748)
        ((Pair x h)
          (if (eq x 7) (eq h (random-from-seed 4354685564936845356)) false)))))
  (prop vector
    (fn ()
      (match (draw-below (random-from-seed 0) 0 10 (limit 10))
        ((Pair x _) (eq x 7))))))
