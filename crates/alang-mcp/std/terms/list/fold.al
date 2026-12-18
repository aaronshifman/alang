(namespace list)
(def fold : (forall (a b e) (-> (-> b a (! e b)) b (List a) (! e b)))
  (fn (f acc xs) (match xs ((Nil) acc) ((Cons x r) (fold f (f acc x) r)))))
