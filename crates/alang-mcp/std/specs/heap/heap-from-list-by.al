(namespace heap)
(spec heap-from-list-by : (forall (a)
                            (-> (-> a a (! [] Int)) (List a) (! [] (Heap a))))
  (prop by-key
    (fn (xs)
      (let ((key (fn (x) (bit-and x 7)))
            (out
              (heap-to-sorted
                (heap-from-list-by
                  (fn (a b) (compare (bit-and a 7) (bit-and b 7)))
                  xs))))
        (if (eq (map key out) (sort (map key xs)))
          (eq (sort out) (sort xs))
          false))))
  (prop size
    (fn (xs)
      (eq (heap-size (heap-from-list-by (fn (a b) (compare b a)) xs))
        (length xs))))
  (prop valid
    (fn (xs) (valid (heap-from-list-by (fn (a b) (compare b a)) xs)))))
