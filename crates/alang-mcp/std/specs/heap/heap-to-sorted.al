(namespace heap)
(spec heap-to-sorted : (forall (a) (-> (Heap a) (! [] (List a))))
  (prop built
    (fn (xs ys k)
      (eq (heap-to-sorted (built xs ys k))
        (drop (bit-and k 7) (sort (append xs ys))))))
  (prop empty (fn () (eq (heap-to-sorted (the (Heap Int) heap-empty)) (Nil)))))
