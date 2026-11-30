(namespace int)
(def min : (-> Int Int (! [] Int)) (fn (a b) (if (<= a b) a b)))
