(namespace result)
(def result-or (fn (r s) (match r ((Ok _) r) ((Err _) s))))
