(namespace task)
(def first-of : (forall (a e)
                  (-> (List (-> Unit (! e a))) (! [exn async | e] (Option a))))
  (fn (ts) (race-all ts)))
