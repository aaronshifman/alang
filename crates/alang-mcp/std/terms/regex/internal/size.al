(namespace regex.internal)
(def size : (-> Ast (! [] Int)) (fn (a) (match a ((AEmpty) 0) ((AClass _ _) 1) ((AAssert _) 1) ((ACat xs) (cap (size-all 0 xs))) ((AAlt xs) (cap (- (size-all 2 xs) 2))) ((ARep lo hi _ x) (let ((s (size x))) (cap (+ (* lo s) (if (< hi 0) (if (> lo 0) 1 (+ s 2)) (* (- hi lo) (+ s 1))))))) ((AGroup _ x) (cap (+ 2 (size x)))))))
