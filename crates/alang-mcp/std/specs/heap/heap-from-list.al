(namespace heap)
(spec heap-from-list : (forall (a) (-> (List a) (! [] (Heap a)))) (prop size (fn (xs) (eq (heap-size (heap-from-list xs)) (length xs)))) (prop sorts (fn (xs) (eq (heap-to-sorted (heap-from-list xs)) (sort xs)))) (prop valid (fn (xs) (valid (heap-from-list xs)))))
