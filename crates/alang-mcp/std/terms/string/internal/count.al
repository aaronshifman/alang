(namespace string.internal)
(def count (fn (c s) (length (filter (fn (d) (eq d c)) (chars s)))))
