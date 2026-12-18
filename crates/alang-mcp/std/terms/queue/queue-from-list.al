(namespace queue)
(def queue-from-list : (forall (a) (-> (List a) (! [] (Queue a))))
  (fn (xs) (check (length xs) xs 0 (Nil))))
