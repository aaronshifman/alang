(namespace task)
(law first-of-shortest-wins
  (fn (x xs)
    (let ((k (+ 1 (length xs))))
      (let ((ps (zip (range 0 k) (Cons x xs))))
        (match (sort-by (delay k) ps)
          ((Cons (Pair i y) _)
            (eq
              (timed
                (fn ()
                  (first-of
                    (map
                      (fn (p)
                        (match p ((Pair _ z) (fn () (after (delay k p) z)))))
                      ps))))
              (Pair (delay k (Pair i y)) (Some y))))
          ((Nil) false))))))
