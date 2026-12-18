(namespace option)
(def unwrap-or : (forall (a) (-> a (Option a) (! [] a)))
  (fn (d o) (match o ((None) d) ((Some x) x))))
