(namespace heap)
(def heap-empty : (forall (a) (Heap a)) (HeapOf (ByCompare) 0 (HeapLeaf)))
