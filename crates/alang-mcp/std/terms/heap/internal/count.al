(namespace heap.internal)
(def count : (forall (a) (-> (HeapTree a) (! [] Int)))
  (fn (t)
    (match t
      ((HeapLeaf) 0)
      ((HeapNode _ _ l r) (+ 1 (+ (count l) (count r)))))))
