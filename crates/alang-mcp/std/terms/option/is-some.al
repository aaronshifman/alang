(namespace option)
(def is-some : (forall (a) (-> (Option a) (! [] Bool)))
  (fn (o) (match o ((None) false) ((Some _) true))))
