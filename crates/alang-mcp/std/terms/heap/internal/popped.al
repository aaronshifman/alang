(namespace heap.internal)
(def popped : (forall (a) (-> Int (Heap a) (! [] (Heap a))))
  (fn (k h)
    (fold (fn (g _) (match (heap-pop-min g) ((None) g) ((Some (Pair _ g2)) g2)))
      h
      (range 0 k))))
