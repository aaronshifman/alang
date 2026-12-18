(namespace array)
(def array-fill : (forall (a) (-> a (Array a) (! [st exn] Unit)))
  (fn (x a)
    (fold (fn (u i) (array-set! i x a)) unit (range 0 (array-length a)))))
