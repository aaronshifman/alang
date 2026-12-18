(namespace heap.internal)
(def tree : (forall (a) (-> (Heap a) (! [] (HeapTree a))))
  (fn (h) (match h ((HeapOf _ _ t) t))))
