(namespace heap)
(spec heap-empty-by : (forall (a) (-> (-> a a (! [] Int)) (! [] (Heap a))))
  (prop empty
    (fn ()
      (let ((h (heap-empty-by (fn (a b) (compare b a)))))
        (if (eq (heap-size h) 0)
          (if (eq (heap-peek-min h) (None)) (valid h) false)
          false))))
  (prop uses-the-order
    (fn (xs)
      (eq
        (heap-to-sorted
          (fold inserted (heap-empty-by (fn (a b) (compare b a))) xs))
        (reverse (sort xs))))))
