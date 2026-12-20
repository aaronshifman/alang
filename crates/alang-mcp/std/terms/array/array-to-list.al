(namespace array)
(def array-to-list : (forall (a) (-> (Array a) (! [st exn div] (List a))))
  (fn (a) (to-list-from a (- (array-length a) 1) (Nil))))
