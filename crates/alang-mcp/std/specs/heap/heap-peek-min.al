(namespace heap)
(spec heap-peek-min : (forall (a) (-> (Heap a) (! [] (Option a))))
  (prop by-order
    (fn (xs)
      (eq (heap-peek-min (heap-from-list-by (fn (a b) (compare b a)) xs))
        (match (reverse (sort xs)) ((Nil) (None)) ((Cons m _) (Some m))))))
  (prop is-first
    (fn (xs)
      (eq (heap-peek-min (heap-from-list xs))
        (match (sort xs) ((Nil) (None)) ((Cons m _) (Some m))))))
  (prop is-pop
    (fn (xs ys k)
      (let ((h (built xs ys k)))
        (eq (heap-peek-min h)
          (option-map (fn (p) (match p ((Pair x _) x))) (heap-pop-min h)))))))
