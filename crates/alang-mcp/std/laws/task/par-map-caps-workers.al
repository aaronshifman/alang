(namespace task)
(law par-map-caps-workers
  (fn (xs) (eq (par-map 20000 (fn (x) (+ x 1)) xs) (map (fn (x) (+ x 1)) xs))))
