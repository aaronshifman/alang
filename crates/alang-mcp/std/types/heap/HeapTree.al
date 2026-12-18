(namespace heap)
(data (HeapTree a) (opaque)
  (HeapLeaf)
  (HeapNode Int a (HeapTree a) (HeapTree a)))
