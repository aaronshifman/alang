(namespace set)
(def set-from-list : (forall (a) (-> (List a) (! [] (Set a))))
  (fn (xs) (fold (fn (acc x) (set-add x acc)) set-empty xs)))
