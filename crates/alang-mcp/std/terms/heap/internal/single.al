(namespace heap.internal)
(def single : (forall (a) (-> a (! [] (HeapTree a))))
  (fn (x) (HeapNode 1 x (HeapLeaf) (HeapLeaf))))
