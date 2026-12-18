(namespace heap.internal)
(spec rebuild : (forall (a)
                  (-> (-> a (! [] (-> a (! [] Int))))
                    (HeapTree a)
                    (! [] (HeapTree a))))
  (prop empty
    (fn () (eq (count (rebuild by-compare (the (HeapTree Int) (HeapLeaf)))) 0)))
  (prop valid
    (fn (xs)
      (let ((t (rebuild (fn (a b) (compare b a)) (tree (heap-from-list xs)))))
        (if (tree-ok (fn (a b) (compare b a)) t)
          (eq (sort (elements t (Nil))) (sort xs))
          false)))))
