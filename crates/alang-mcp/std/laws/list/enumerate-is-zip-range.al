(namespace list)
(law enumerate-is-zip-range
  (fn (xs) (eq (enumerate xs) (zip (range 0 (length xs)) xs))))
