(namespace array)
(def array-to-list : (forall (a) (-> (Array a) (! [st exn div] (List a))))
  (fn (a) (map (fn (i) (array-get i a)) (range 0 (array-length a)))))
