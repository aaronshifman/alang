(namespace option)
(def option-map : (forall (a b e)
                    (-> (-> a (! e b)) (Option a) (! e (Option b))))
  (fn (f o) (match o ((None) (None)) ((Some x) (Some (f x))))))
