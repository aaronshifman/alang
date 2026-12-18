(namespace heap)
(spec heap-merge : (forall (a) (-> (Heap a) (Heap a) (! [] (Heap a))))
  (prop empty-first
    (fn (xs)
      (eq
        (heap-to-sorted
          (heap-merge (the (Heap Int) heap-empty)
            (heap-from-list-by (fn (a b) (compare b a)) xs)))
        (reverse (sort xs)))))
  (prop fast
    (fn (xs ys)
      (let ((h (heap-from-list xs)) (g (heap-from-list ys)))
        (eq (shape (tree (heap-merge h g)))
          (shape (merge by-compare (tree h) (tree g)))))))
  (prop first-order
    (fn (xs ys)
      (eq
        (heap-to-sorted
          (heap-merge (heap-from-list-by (fn (a b) (compare b a)) xs)
            (heap-from-list-by (fn (a b) (compare b a)) ys)))
        (reverse (sort (append xs ys))))))
  (prop mixed-orders
    (fn (xs ys k)
      (let ((up (heap-from-list xs))
            (down
              (popped (bit-and k 3)
                (heap-from-list-by (fn (a b) (compare b a)) ys)))
            (all-up
              (sort (append xs (drop (bit-and k 3) (reverse (sort ys)))))))
        (let ((a (heap-merge down up)) (b (heap-merge up down)))
          (if (if (valid a) (valid b) false)
            (if (eq (heap-to-sorted a)
                  (if (eq (heap-size down) 0) all-up (reverse all-up)))
              (eq (heap-to-sorted b) (if (eq xs (Nil)) (reverse all-up) all-up))
              false)
            false)))))
  (prop multiset
    (fn (xs ys)
      (eq (heap-to-sorted (heap-merge (heap-from-list xs) (heap-from-list ys)))
        (sort (append xs ys)))))
  (prop size
    (fn (xs ys)
      (eq (heap-size (heap-merge (heap-from-list xs) (heap-from-list ys)))
        (+ (length xs) (length ys)))))
  (prop sizes
    (fn (xs ys k zs)
      (let ((h (built xs ys k)) (g (heap-from-list zs)))
        (eq (heap-size (heap-merge g h)) (+ (heap-size g) (heap-size h))))))
  (prop valid
    (fn (xs ys k zs)
      (let ((h (built xs ys k)) (g (heap-from-list zs)))
        (if (valid (heap-merge h g)) (valid (heap-merge g h)) false)))))
