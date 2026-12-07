(namespace fmt.internal)
(def places : (-> Int (! [] Int)) (fn (d) (clamp 0 100 d)))
