(namespace random.internal)
(def state : (-> Gen (! [] Int)) (fn (g) (match g ((GenState s) s))))
