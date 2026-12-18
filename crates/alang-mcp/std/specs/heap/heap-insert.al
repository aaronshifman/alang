(namespace heap)
(spec heap-insert : (forall (a) (-> a (Heap a) (! [] (Heap a))))
  (prop adds
    (fn (xs x)
      (eq (heap-to-sorted (heap-insert x (heap-from-list xs)))
        (sort (Cons x xs)))))
  (prop adds-built
    (fn (xs ys k x)
      (eq (heap-to-sorted (heap-insert x (built xs ys k)))
        (sort (Cons x (drop (bit-and k 7) (sort (append xs ys))))))))
  (prop by-order
    (fn (xs x)
      (eq
        (heap-to-sorted
          (heap-insert x (heap-from-list-by (fn (a b) (compare b a)) xs)))
        (reverse (sort (Cons x xs))))))
  (prop size (fn (h x) (eq (heap-size (heap-insert x h)) (+ 1 (heap-size h)))))
  (prop valid (fn (h x) (valid (heap-insert x h))))
  (prop valid-built (fn (xs ys k x) (valid (heap-insert x (built xs ys k))))))
