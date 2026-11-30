(namespace heap.internal)
(def merge : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) (HeapTree a) (HeapTree a) (! [div] (HeapTree a)))) (fn (cmp s t) (match s ((HeapLeaf) t) ((HeapNode _ x sl sr) (match t ((HeapLeaf) s) ((HeapNode _ y tl tr) (if (<= (cmp x y) 0) (node x sl (merge cmp sr t)) (node y tl (merge cmp s tr)))))))))
