(namespace array)
(def array-fill : (forall (a) (-> a (Array a) (! [st exn] Unit)))
  (fn (x a) (fill-from x a 0 (array-length a))))
