(namespace result)
(def result-or : (forall (a x)
                   (-> (Result a x) (Result a x) (! [] (Result a x))))
  (fn (r s) (match r ((Ok _) r) ((Err _) s))))
