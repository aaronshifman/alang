(namespace task)
(def first-of (fn (ts) (race-all ts)))
