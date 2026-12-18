(namespace heap)
(spec heap-size : (forall (a) (-> (Heap a) (! [] Int)))
  (prop built
    (fn (xs ys k)
      (eq (heap-size (built xs ys k))
        (length (drop (bit-and k 7) (append xs ys))))))
  (prop is-count (fn (h) (eq (heap-size h) (length (heap-to-sorted h))))))
