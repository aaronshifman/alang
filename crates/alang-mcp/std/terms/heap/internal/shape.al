(namespace heap.internal)
(def shape : (forall (a) (-> (HeapTree a) (! [] (List (Pair Int a)))))
  (fn (t)
    (match t
      ((HeapLeaf) (Nil))
      ((HeapNode r x l rt) (Cons (Pair r x) (append (shape l) (shape rt)))))))
