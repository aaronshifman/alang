(namespace result)
(def to-option : (forall (a x) (-> (Result a x) (! [] (Option a))))
  (fn (r) (match r ((Ok v) (Some v)) ((Err _) (None)))))
