(namespace heap.internal)
(def inserted : (forall (a) (-> (Heap a) a (! [] (Heap a))))
  (fn (h x) (heap-insert x h)))
