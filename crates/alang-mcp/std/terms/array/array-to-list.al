(namespace array)
(def array-to-list (fn (a) (map (fn (i) (array-get a i)) (range 0 (array-length a)))))
