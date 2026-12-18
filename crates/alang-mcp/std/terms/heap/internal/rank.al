(namespace heap.internal)
(def rank : (forall (a) (-> (HeapTree a) (! [] Int)))
  (fn (t) (match t ((HeapLeaf) 0) ((HeapNode r _ _ _) r))))
