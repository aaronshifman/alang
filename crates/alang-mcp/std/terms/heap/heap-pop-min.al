(namespace heap)
(def heap-pop-min : (forall (a) (-> (Heap a) (! [] (Option (Pair a (Heap a))))))
  (fn (h)
    (match h
      ((HeapOf c n t)
        (match t
          ((HeapLeaf) (None))
          ((HeapNode _ x l r)
            (Some (Pair x (HeapOf c (- n 1) (merge (cmp-of c) l r))))))))))
