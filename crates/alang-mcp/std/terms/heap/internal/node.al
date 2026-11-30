(namespace heap.internal)
(def node : (forall (a) (-> a (HeapTree a) (HeapTree a) (! [] (HeapTree a)))) (fn (x a b) (if (>= (rank a) (rank b)) (HeapNode (+ (rank b) 1) x a b) (HeapNode (+ (rank a) 1) x b a))))
