(namespace list)
(def find : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e (Option a))))
  (fn (p xs)
    (match xs ((Nil) (None)) ((Cons x r) (if (p x) (Some x) (find p r))))))
