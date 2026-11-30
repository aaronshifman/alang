(namespace queue)
(spec queue-from-list : (forall (a) (-> (List a) (! [] (Queue a)))) (prop round-trip (fn (xs) (eq (queue-to-list (queue-from-list xs)) xs))) (prop size (fn (xs) (eq (queue-size (queue-from-list xs)) (length xs)))) (prop valid (fn (xs) (valid (queue-from-list xs)))))
