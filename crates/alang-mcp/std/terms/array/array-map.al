(namespace array)
(def array-map : (forall (a b e) (-> (-> a (! e b)) (Array a) (! [st exn div | e] (Option (Array b))))) (fn (f a) (array-from-list (map f (array-to-list a)))))
