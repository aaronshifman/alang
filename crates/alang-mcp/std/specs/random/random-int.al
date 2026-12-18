(namespace random)
(spec random-int : (-> Int Int Gen (! [exn] (Pair Int Gen)))
  (prop full-range-vector
    (fn ()
      (eq
        (draws (fn (h) (random-int -4611686018427387904 4611686018427387903 h))
          (random-from-seed 0)
          2)
        (Cons -3770609173976601753 (Cons 1097491722282735498 (Nil))))))
  (prop in-range
    (fn (g a b)
      (match (random-int a b g)
        ((Pair x _)
          (if (<= a b)
            (if (<= a x) (<= x b) false)
            (if (<= b x) (<= x a) false))))))
  (prop singleton (fn (g a) (match (random-int a a g) ((Pair x _) (eq x a)))))
  (prop small-range-vector
    (fn ()
      (eq (draws (fn (h) (random-int 0 9 h)) (random-from-seed 0) 5)
        (Cons 7 (Cons 9 (Cons 9 (Cons 7 (Cons 1 (Nil)))))))))
  (prop swapped (fn (g a b) (eq (random-int a b g) (random-int b a g))))
  (prop swapped-vector
    (fn () (match (random-int 9 3 (random-from-seed 5)) ((Pair x _) (eq x 6)))))
  (prop top-vector
    (fn ()
      (match (random-int 1 4611686018427387903 (random-from-seed 0))
        ((Pair x _) (eq x 2726381431439087028)))))
  (prop wide-in-range
    (fn (g a b)
      (let ((lo (- -4611686018427387904 (- 0 (bit-and a 1023))))
            (hi (- 4611686018427387903 (bit-and b 1023))))
        (match (random-int lo hi g)
          ((Pair x _) (if (<= lo x) (<= x hi) false))))))
  (prop wide-vector
    (fn ()
      (match (random-int -4611686018427387904 0 (random-from-seed 5))
        ((Pair x _) (eq x -3882106184627435647)))))
  (prop widest-vectors
    (fn ()
      (if (match (random-int 0 4611686018427387902 (random-from-seed 0))
            ((Pair x _) (eq x 2726381431439087027)))
        (match (random-int 0 4611686018427387903 (random-from-seed 0))
          ((Pair x _) (eq x 1097491722282735498)))
        false))))
