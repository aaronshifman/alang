(namespace heap)
(data (Heap a) (opaque) (generate-via heap-from-list) (canonical-via heap-to-sorted) (HeapOf (-> a (! [] (-> a (! [] Int)))) Int (HeapTree a)))
