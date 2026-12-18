(namespace task)
(law par-map-keeps-input-order
  (fn (n xs)
    (eq (par-map (workers n) (fn (x) (after (% (abs x) 7) (* x 2))) xs)
      (map (fn (x) (* x 2)) xs))))
