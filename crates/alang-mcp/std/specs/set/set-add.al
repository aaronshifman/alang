(namespace set)
(spec set-add : (forall (a) (-> a (Set a) (! [] (Set a))))
  (prop model
    (fn (xs x)
      (agrees (set-add x (set-from-list xs)) (insert x (sorted-dedup xs))))))
