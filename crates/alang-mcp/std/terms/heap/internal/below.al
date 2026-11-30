(namespace heap.internal)
(def below : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) a (HeapTree a) (! [] Bool))) (fn (cmp x t) (match t ((HeapLeaf) true) ((HeapNode _ y _ _) (<= (cmp x y) 0)))))
