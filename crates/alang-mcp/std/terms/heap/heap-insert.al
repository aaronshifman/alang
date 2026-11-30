(namespace heap)
(def heap-insert : (forall (a) (-> a (Heap a) (! [] (Heap a)))) (fn (x h) (match h ((HeapOf c n t) (HeapOf c (+ n 1) (merge c (HeapNode 1 x (HeapLeaf) (HeapLeaf)) t))))))
