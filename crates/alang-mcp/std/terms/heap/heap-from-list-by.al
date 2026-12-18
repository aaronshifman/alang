(namespace heap)
(def heap-from-list-by : (forall (a)
                           (-> (-> a a (! [] Int)) (List a) (! [] (Heap a))))
  (fn (cmp xs) (fold inserted (heap-empty-by cmp) xs)))
