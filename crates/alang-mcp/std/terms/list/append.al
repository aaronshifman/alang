(namespace list)
(def append : (forall (a) (-> (List a) (List a) (! [] (List a))))
  (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
