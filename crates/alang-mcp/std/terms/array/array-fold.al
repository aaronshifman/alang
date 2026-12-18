(namespace array)
(def array-fold : (forall (a b e)
                    (-> (-> b a (! e b)) b (Array a) (! [st exn div | e] b)))
  (fn (f init a) (fold f init (array-to-list a))))
