(namespace task)
(spec worker-pool : (forall (a b e)
                      (-> Int
                        (-> a (! e b))
                        (Chan a)
                        (Chan b)
                        (! [exn async div | e] Unit)))
  (prop example
    (fn ()
      (let ((out (chan 3)))
        (let ((u
                (worker-pool 2
                  (fn (x) (* x x))
                  (closed-chan (Cons 1 (Cons 2 (Cons 3 (Nil)))))
                  out)))
          (eq (sort (drain out)) (Cons 1 (Cons 4 (Cons 9 (Nil)))))))))
  (prop maps-every-input
    (fn (n xs)
      (let ((out (chan (length xs))))
        (let ((u
                (worker-pool (workers n)
                  (fn (x) (* x 2))
                  (closed-chan xs)
                  out)))
          (eq (sort (drain out)) (sort (map (fn (x) (* x 2)) xs)))))))
  (prop while-fed
    (fn (n xs)
      (let ((in (chan 1)) (out (chan (length xs))))
        (let ((u
                (scope
                  (fn (s)
                    (let ((p
                            (spawn (fn () (let ((v (feed in xs))) (close in)))
                              s)))
                      (worker-pool (workers n) (fn (x) (- x 1)) in out))))))
          (eq (sort (drain out)) (sort (map (fn (x) (- x 1)) xs))))))))
