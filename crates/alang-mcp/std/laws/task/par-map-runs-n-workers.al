(namespace task)
(law par-map-runs-n-workers
  (fn (n xs)
    (let ((m (workers n)))
      (match (timed (fn () (par-map m (after 10) xs)))
        ((Pair dt ys)
          (if (eq ys xs) (eq dt (* 10 (rounds m (length xs)))) false))))))
