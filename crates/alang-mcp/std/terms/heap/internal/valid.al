(namespace heap.internal)
(def valid : (forall (a) (-> (Heap a) (! [] Bool)))
  (fn (h)
    (match h
      ((HeapOf o n t) (if (eq n (count t)) (tree-ok (cmp-of o) t) false)))))
