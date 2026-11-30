(namespace heap)
(data (HeapOrder a) (opaque) (ByCompare) (ByFn (-> a (! [] (-> a (! [] Int))))))
