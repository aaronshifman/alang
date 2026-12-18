(namespace task)
(law first-of-cancels-the-rest
  (fn (x xs)
    (let ((done (mutex 0)))
      (let ((ts
              (map
                (fn (y)
                  (fn ()
                    (let ((u (sleep (+ 2 (abs (% y 5))))))
                      (let ((v (with-mutex (fn (c) (Pair (+ c 1) unit)) done)))
                        y))))
                xs)))
        (let ((r (first-of (Cons (fn () (after 1 x)) ts))) (u (sleep 20)))
          (if (eq r (Some x))
            (eq (with-mutex (fn (c) (Pair c c)) done) 0)
            false))))))
