(namespace heap)
(def heap-size : (forall (a) (-> (Heap a) (! [] Int)))
  (fn (h) (match h ((HeapOf _ n _) n))))
