(namespace float)
(def lerp : (-> Float Float Float (! [] Float)) (fn (a b t) (if (if (<=. t 0.0) (<=. 0.0 t) false) a (if (eq t 1.0) b (+. a (*. t (-. b a)))))))
