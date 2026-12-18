(namespace array)
(law array-map-left-to-right
  (fn (x xs)
    (let ((seen (ref (the (List Int) (Nil)))))
      (match (array-map
               (fn (y)
                 (let ((u (ref-set! (Cons y (ref-get seen)) seen))) (show y)))
               (of x xs))
        ((Some b)
          (if (eq (reverse (ref-get seen)) (Cons x xs))
            (eq (array-to-list b) (map show (Cons x xs)))
            false))
        ((None) false)))))
