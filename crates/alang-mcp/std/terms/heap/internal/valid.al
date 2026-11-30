(namespace heap.internal)
(def valid : (forall (a) (-> (Heap a) (! [] Bool))) (fn (h) (match h ((HeapOf c n t) (if (eq n (count t)) (tree-ok c t) false)))))
