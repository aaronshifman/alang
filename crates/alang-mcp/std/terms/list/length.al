(namespace list)
(def length : (forall (a) (-> (List a) (! [] Int)))
  (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))
