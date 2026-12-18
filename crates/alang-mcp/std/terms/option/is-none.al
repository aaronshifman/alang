(namespace option)
(def is-none : (forall (a) (-> (Option a) (! [] Bool)))
  (fn (o) (match o ((None) true) ((Some _) false))))
