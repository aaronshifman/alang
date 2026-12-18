(namespace map.internal)
(def shaped
  (fn (m)
    (match m
      ((MapLeaf) true)
      ((MapNode s _ _ l r)
        (let ((sl (count l))
              (sr (count r))
              (sized (eq s (+ 1 (+ sl sr))))
              (few (<= (+ sl sr) 1))
              (left-ok (<= sl (* 3 sr)))
              (right-ok (<= sr (* 3 sl))))
          (all (fn (b) b)
            (Cons sized
              (Cons (if few true (if left-ok right-ok false))
                (Cons (shaped l) (Cons (shaped r) (Nil)))))))))))
