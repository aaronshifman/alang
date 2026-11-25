(namespace array)
(def array-fill (fn (a x) (fold (fn (u i) (array-set! a i x)) unit (range 0 (array-length a)))))
