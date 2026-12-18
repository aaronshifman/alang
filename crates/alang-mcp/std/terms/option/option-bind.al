(namespace option)
(def option-bind : (forall (a b e)
                     (-> (-> a (! e (Option b))) (Option a) (! e (Option b))))
  (fn (f o) (match o ((None) (None)) ((Some x) (f x)))))
