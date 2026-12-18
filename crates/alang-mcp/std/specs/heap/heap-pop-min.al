(namespace heap)
(spec heap-pop-min : (forall (a)
                       (-> (Heap a) (! [] (Option (Pair a (Heap a))))))
  (prop by-order
    (fn (xs)
      (match (heap-pop-min (heap-from-list-by (fn (a b) (compare b a)) xs))
        ((None) (eq xs (Nil)))
        ((Some (Pair m h))
          (if (all (fn (x) (>= m x)) xs)
            (eq (heap-to-sorted h) (drop 1 (reverse (sort xs))))
            false)))))
  (prop is-min
    (fn (xs)
      (match (heap-pop-min (heap-from-list xs))
        ((None) (eq xs (Nil)))
        ((Some (Pair m h))
          (if (all (fn (x) (<= m x)) xs)
            (eq (heap-to-sorted h) (drop 1 (sort xs)))
            false)))))
  (prop rest
    (fn (xs ys k)
      (let ((s (drop (bit-and k 7) (sort (append xs ys)))))
        (eq
          (option-map
            (fn (p) (match p ((Pair x h) (Pair x (heap-to-sorted h)))))
            (heap-pop-min (built xs ys k)))
          (match s ((Nil) (None)) ((Cons x r) (Some (Pair x r))))))))
  (prop size
    (fn (xs ys k)
      (let ((h (built xs ys k)))
        (match (heap-pop-min h)
          ((None) (eq (heap-size h) 0))
          ((Some (Pair _ g)) (eq (heap-size g) (- (heap-size h) 1)))))))
  (prop valid
    (fn (xs ys k)
      (match (heap-pop-min (built xs ys k))
        ((None) true)
        ((Some (Pair _ h)) (valid h))))))
