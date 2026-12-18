(namespace task)
(law with-timeout-cancels-overrun
  (fn (ms d x y)
    (let ((t (+ 1 (abs (% ms 20)))) (done (mutex 0)))
      (let ((r
              (with-timeout t
                y
                (fn ()
                  (let ((u (sleep (+ t (+ 1 (abs (% d 5)))))))
                    (let ((v (with-mutex (fn (c) (Pair (+ c 1) unit)) done)))
                      x)))))
            (u (sleep 30)))
        (if (eq r y) (eq (with-mutex (fn (c) (Pair c c)) done) 0) false)))))
