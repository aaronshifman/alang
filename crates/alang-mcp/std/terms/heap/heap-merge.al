(namespace heap)
(def heap-merge : (forall (a) (-> (Heap a) (Heap a) (! [] (Heap a)))) (fn (h1 h2) (match h1 ((HeapOf c n t) (match h2 ((HeapOf _ m u) (HeapOf c (+ n m) (merge c t u))))))))
