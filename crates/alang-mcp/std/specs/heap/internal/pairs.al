(namespace heap.internal)
(spec pairs : (forall (a)
                (-> (-> a (! [] (-> a (! [] Int))))
                  (List (HeapTree a))
                  (! [] (List (HeapTree a)))))
  (prop half
    (fn (xs)
      (let ((n (length xs)) (m (length (pairs by-compare (map single xs)))))
        (if (eq (+ m m) n) true (eq (- (+ m m) 1) n)))))
  (prop keeps
    (fn (xs ys)
      (let ((ts
              (pairs by-compare
                (Cons (tree (heap-from-list xs)) (map single ys)))))
        (if (all (fn (t) (tree-ok by-compare t)) ts)
          (eq (sort (fold (fn (acc t) (elements t acc)) (Nil) ts))
            (sort (append xs ys)))
          false)))))
