(namespace heap.internal)
(def cmp-of : (forall (a)
                (-> (HeapOrder a) (! [] (-> a (! [] (-> a (! [] Int)))))))
  (fn (o) (match o ((ByCompare) by-compare) ((ByFn f) f))))
