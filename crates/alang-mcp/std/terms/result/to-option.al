(namespace result)
(def to-option (fn (r) (match r ((Ok v) (Some v)) ((Err _) (None)))))
