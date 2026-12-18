(namespace http.internal)
(spec best : (-> String
               (List
                 (Pair String
                   (Pair Int (Pair (List Int) (List (Pair String String))))))
               (! [exn] (Option Choice)))
  (prop examples
    (fn ()
      (let ((hit
              (fn (m i k)
                (Pair m
                  (Pair i (Pair k (Cons (Pair "i" (from-int i)) (Nil)))))))
            (chose
              (fn (i) (Some (Chose i (Cons (Pair "i" (from-int i)) (Nil)))))))
        (all (fn (x) (match x ((Pair (Pair m hs) r) (eq (best m hs) r))))
          (Cons (Pair (Pair "GET" (Nil)) (None))
            (Cons
              (Pair (Pair "GET" (Cons (hit "POST" 0 (Cons 3 (Nil))) (Nil)))
                (None))
              (Cons
                (Pair
                  (Pair "GET"
                    (Cons (hit "POST" 0 (Cons 3 (Nil)))
                      (Cons (hit "GET" 1 (Cons 2 (Nil))) (Nil))))
                  (chose 1))
                (Cons
                  (Pair
                    (Pair "GET"
                      (Cons (hit "GET" 0 (Cons 2 (Nil)))
                        (Cons (hit "GET" 1 (Cons 3 (Nil))) (Nil))))
                    (chose 1))
                  (Cons
                    (Pair
                      (Pair "GET"
                        (Cons (hit "GET" 0 (Cons 3 (Nil)))
                          (Cons (hit "GET" 1 (Cons 2 (Nil))) (Nil))))
                      (chose 0))
                    (Cons
                      (Pair
                        (Pair "GET"
                          (Cons (hit "GET" 0 (Cons 2 (Nil)))
                            (Cons (hit "*" 1 (Cons 2 (Nil))) (Nil))))
                        (chose 0))
                      (Cons
                        (Pair
                          (Pair "GET"
                            (Cons (hit "*" 0 (Cons 2 (Cons 1 (Nil))))
                              (Cons (hit "GET" 1 (Cons 2 (Cons 3 (Nil))))
                                (Cons (hit "GET" 2 (Cons 2 (Cons 3 (Nil))))
                                  (Nil)))))
                          (chose 1))
                        (Cons
                          (Pair
                            (Pair "get"
                              (Cons (hit "GET" 0 (Cons 2 (Nil))) (Nil)))
                            (None))
                          (Cons
                            (Pair
                              (Pair "GET"
                                (Cons (hit "*" 0 (Cons 2 (Nil))) (Nil)))
                              (chose 0))
                            (Cons
                              (Pair
                                (Pair "*"
                                  (Cons (hit "GET" 0 (Cons 3 (Nil)))
                                    (Cons (hit "*" 1 (Cons 2 (Nil))) (Nil))))
                                (chose 1))
                              (Cons
                                (Pair
                                  (Pair "*"
                                    (Cons (hit "GET" 0 (Cons 3 (Nil))) (Nil)))
                                  (None))
                                (Nil)))))))))))))))))
