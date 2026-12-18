(namespace heap.internal)
(def elements : (forall (a) (-> (HeapTree a) (List a) (! [] (List a))))
  (fn (t acc)
    (match t
      ((HeapLeaf) acc)
      ((HeapNode _ x l r) (Cons x (elements l (elements r acc)))))))
