(namespace http.internal)
(law respond-producer-examples
  (fn ()
    (let ((pull
            (fn (body n)
              (match ((http-handler body) (get "/"))
                ((SrvResponse _ _ b)
                  (match b
                    ((BodyChunks f)
                      (map (fn (i) (catch-fault (fn () (f unit)))) (range 0 n)))
                    (_ (Nil)))))))
          (ran (ref 0)))
      (all (fn (x) x)
        (Cons
          (eq (pull (fn (req) (let ((u (write #x"61"))) (panic "late"))) 3)
            (Cons (Ok (Some #x"61"))
              (Cons (Err (Pair "eval.panic" "late"))
                (Cons
                  (Err
                    (Pair "eval.panic"
                      "http-handler: the body faulted on an earlier call"))
                  (Nil)))))
          (Cons
            (let ((o
                    (pull
                      (fn (req)
                        (let ((u (write #x"61"))
                              (u (write #x"62"))
                              (u (http.finish))
                              (u (ref-set! 1 ran)))
                          (write #x"63")))
                      4)))
              (eq (Pair o (ref-get ran))
                (Pair
                  (Cons (Ok (Some #x"61"))
                    (Cons (Ok (Some #x"62"))
                      (Cons (Ok (None)) (Cons (Ok (None)) (Nil)))))
                  0)))
            (Cons
              (eq (pull (fn (req) (write #x"61")) 3)
                (Cons (Ok (Some #x"61"))
                  (Cons (Ok (None)) (Cons (Ok (None)) (Nil)))))
              (Nil))))))))
