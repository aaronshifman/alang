(namespace set)
(def set-union : (forall (a) (-> (Set a) (Set a) (! [] (Set a))))
  (fn (a b)
    (match b ((SetOf mb) (map-fold (fn (acc x _) (set-add x acc)) a mb)))))
