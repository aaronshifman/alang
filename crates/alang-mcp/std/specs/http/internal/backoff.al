(namespace http.internal)
(spec backoff : (-> Int (! [] Int))
  (prop examples
    (fn ()
      (all (fn (p) (match p ((Pair d n) (eq (backoff d) n))))
        (Cons (Pair 0 10)
          (Cons (Pair -5 10)
            (Cons (Pair 1 2)
              (Cons (Pair 10 20)
                (Cons (Pair 20 40)
                  (Cons (Pair 320 640)
                    (Cons (Pair 499 998)
                      (Cons (Pair 500 1000)
                        (Cons (Pair 501 1000)
                          (Cons (Pair 640 1000)
                            (Cons (Pair 1000 1000) (Nil)))))))))))))))
  (prop from-a-success
    (fn ()
      (eq
        (reverse
          (fold
            (fn (ps i) (match ps ((Cons p _) (Cons (backoff p) ps)) ((Nil) ps)))
            (Cons 0 (Nil))
            (range 0 9)))
        (Cons 0
          (Cons 10
            (Cons 20
              (Cons 40
                (Cons 80
                  (Cons 160
                    (Cons 320
                      (Cons 640 (Cons 1000 (Cons 1000 (Nil)))))))))))))))
