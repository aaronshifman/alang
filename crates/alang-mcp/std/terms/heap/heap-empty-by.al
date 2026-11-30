(namespace heap)
(def heap-empty-by : (forall (a) (-> (-> a a (! [] Int)) (! [] (Heap a)))) (fn (cmp) (HeapOf cmp 0 (HeapLeaf))))
