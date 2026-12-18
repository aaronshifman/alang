(namespace option)
(def option-or : (forall (a) (-> (Option a) (Option a) (! [] (Option a))))
  (fn (o p) (match o ((None) p) ((Some _) o))))
