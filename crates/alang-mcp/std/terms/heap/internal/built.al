(namespace heap.internal)
(def built : (forall (a) (-> (List a) (List a) Int (! [] (Heap a)))) (fn (xs ys k) (popped (bit-and k 7) (heap-merge (heap-from-list xs) (heap-from-list (reverse (sort ys)))))))
