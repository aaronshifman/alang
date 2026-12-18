(namespace heap)
(def heap-merge : (forall (a) (-> (Heap a) (Heap a) (! [] (Heap a))))
  (fn (h1 h2)
    (match h1
      ((HeapOf o n t)
        (match h2
          ((HeapOf p m u)
            (match t
              ((HeapLeaf) h2)
              ((HeapNode _ _ _ _)
                (let ((c (cmp-of o)))
                  (HeapOf o
                    (+ n m)
                    (merge c t (if (same-order o p) u (rebuild c u)))))))))))))
