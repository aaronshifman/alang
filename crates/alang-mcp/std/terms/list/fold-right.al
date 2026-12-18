(namespace list)
(def fold-right : (forall (a b e) (-> (-> a b (! e b)) b (List a) (! e b)))
  (fn (f z xs) (match xs ((Nil) z) ((Cons x r) (f x (fold-right f z r))))))
