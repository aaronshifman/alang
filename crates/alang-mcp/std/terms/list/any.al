(namespace list)
(def any : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e Bool)))
  (fn (p xs) (match xs ((Nil) false) ((Cons x r) (if (p x) true (any p r))))))
