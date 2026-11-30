(namespace heap.internal)
(def tree-ok : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) (HeapTree a) (! [] Bool))) (fn (cmp t) (match t ((HeapLeaf) true) ((HeapNode r x l rt) (if (eq r (+ 1 (rank rt))) (if (>= (rank l) (rank rt)) (if (below cmp x l) (if (below cmp x rt) (if (tree-ok cmp l) (tree-ok cmp rt) false) false) false) false) false)))))
