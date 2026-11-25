(namespace set)
(spec set-add : (forall (a) (-> (Set a) a (! [] (Set a)))) (prop model (fn (xs x) (agrees (set-add (set-from-list xs) x) (insert x (sorted-dedup xs))))))
