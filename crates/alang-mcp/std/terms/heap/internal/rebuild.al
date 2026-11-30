(namespace heap.internal)
(def rebuild : (forall (a) (-> (-> a (! [] (-> a (! [] Int)))) (HeapTree a) (! [] (HeapTree a)))) (fn (cmp t) (merge-all cmp (map single (elements t (Nil))))))
