(namespace heap)
(def heap-peek-min : (forall (a) (-> (Heap a) (! [] (Option a))))
  (fn (h)
    (match h
      ((HeapOf _ _ t)
        (match t ((HeapLeaf) (None)) ((HeapNode _ x _ _) (Some x)))))))
