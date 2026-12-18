(namespace heap.internal)
(spec cmp-of : (forall (a)
                 (-> (HeapOrder a) (! [] (-> a (! [] (-> a (! [] Int)))))))
  (prop compare (fn (x y) (eq ((cmp-of (ByCompare)) x y) (compare x y))))
  (prop given
    (fn (x y)
      (eq ((cmp-of (ByFn (fn (a b) (compare b a)))) x y) (compare y x)))))
