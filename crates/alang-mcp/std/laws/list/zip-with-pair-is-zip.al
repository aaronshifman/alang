(namespace list)
(law zip-with-pair-is-zip
  (fn (xs ys) (eq (zip-with (fn (x y) (Pair x y)) xs ys) (zip xs ys))))
