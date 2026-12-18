(namespace heap.internal)
(def same-order : (forall (a) (-> (HeapOrder a) (HeapOrder a) (! [] Bool)))
  (fn (o p)
    (match o
      ((ByFn _) false)
      ((ByCompare) (match p ((ByCompare) true) ((ByFn _) false))))))
