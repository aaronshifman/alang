(namespace heap)
(def heap-empty : (forall (a) (Heap a)) (HeapOf by-compare 0 (HeapLeaf)))
