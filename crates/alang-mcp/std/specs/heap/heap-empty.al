(namespace heap)
(spec heap-empty : (forall (a) (Heap a))
  (prop ascending
    (fn (xs)
      (eq (heap-to-sorted (fold inserted (the (Heap Int) heap-empty) xs))
        (sort xs))))
  (prop empty
    (fn ()
      (if (eq (heap-size (the (Heap Int) heap-empty)) 0)
        (eq (heap-peek-min (the (Heap Int) heap-empty)) (None))
        false)))
  (prop valid (fn () (valid (the (Heap Int) heap-empty)))))
