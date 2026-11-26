(namespace task)
(law worker-pool-runs-n-workers (fn (n xs) (let ((m (workers n)) (out (chan (length xs)))) (let ((in (closed-chan xs))) (match (timed (fn () (worker-pool m (after 10) in out))) ((Pair dt _) (if (eq dt (* 10 (rounds m (length xs)))) (eq (sort (drain out)) (sort xs)) false)))))))
