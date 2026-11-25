(namespace string.internal)
(def without (fn (c s) (from-chars (filter (fn (d) (not (eq d c))) (chars s)))))
