(namespace set)
(def set-diff : (forall (a) (-> (Set a) (Set a) (! [] (Set a))))
  (fn (a b)
    (match b ((SetOf mb) (map-fold (fn (acc x _) (set-remove x acc)) a mb)))))
