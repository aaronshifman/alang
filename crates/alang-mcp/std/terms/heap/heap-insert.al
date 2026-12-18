(namespace heap)
(def heap-insert : (forall (a) (-> a (Heap a) (! [] (Heap a))))
  (fn (x h)
    (match h
      ((HeapOf o n t)
        (HeapOf o
          (+ n 1)
          (merge (cmp-of o) (HeapNode 1 x (HeapLeaf) (HeapLeaf)) t))))))
