(namespace array)
(def array-to-list (fn (a) (map (fn (i) (array-get i a)) (range 0 (array-length a)))))
