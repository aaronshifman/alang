(namespace list)
(def all : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e Bool)))
  (fn (p xs) (match xs ((Nil) true) ((Cons x r) (if (p x) (all p r) false)))))
