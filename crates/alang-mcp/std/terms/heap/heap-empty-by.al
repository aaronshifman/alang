(namespace heap)
(def heap-empty-by : (forall (a) (-> (-> a a (! [] Int)) (! [] (Heap a))))
  (fn (cmp) (HeapOf (ByFn cmp) 0 (HeapLeaf))))
