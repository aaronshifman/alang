(namespace int)
(spec clamp : (-> Int Int Int (! [] Int))
  (prop examples
    (fn ()
      (if (eq (clamp 0 10 -5) 0)
        (if (eq (clamp 0 10 15) 10) (eq (clamp 0 10 5) 5) false)
        false)))
  (prop inside
    (fn (x lo hi)
      (if (<= lo x) (if (<= x hi) (eq (clamp lo hi x) x) true) true)))
  (prop inverted (fn (x lo hi) (if (> lo hi) (eq (clamp lo hi x) lo) true)))
  (prop within
    (fn (x lo hi)
      (if (<= lo hi)
        (let ((c (clamp lo hi x))) (if (<= lo c) (<= c hi) false))
        true))))
