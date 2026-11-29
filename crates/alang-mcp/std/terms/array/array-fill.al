(namespace array)
(def array-fill (fn (x a) (fold (fn (u i) (array-set! i x a)) unit (range 0 (array-length a)))))
