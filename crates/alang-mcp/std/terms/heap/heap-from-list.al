(namespace heap)
(def heap-from-list : (forall (a) (-> (List a) (! [] (Heap a))))
  (fn (xs) (fold inserted heap-empty xs)))
