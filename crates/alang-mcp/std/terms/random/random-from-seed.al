(namespace random)
(def random-from-seed : (-> Int (! [] Gen)) (fn (seed) (GenState seed)))
