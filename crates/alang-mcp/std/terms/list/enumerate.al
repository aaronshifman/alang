(namespace list)
(def enumerate : (forall (a) (-> (List a) (! [] (List (Pair Int a)))))
  (fn (xs) (enumerate-from 0 xs)))
