(namespace http.internal)
(spec keep? : (forall (e)
                (-> Bool ServerRequest (ServerResponse e) (! [exn] Bool)))
  (prop examples
    (fn ()
      (let ((full (text 200 "x")) (chunks (stream 200 "x/y" (fn () (None)))))
        (all
          (fn (x)
            (match x
              ((Pair (Pair stop (Pair req resp)) want)
                (eq (keep? stop req resp) want))))
          (Cons (Pair (Pair false (Pair (req-v "GET" 1 (Nil)) full)) true)
            (Cons (Pair (Pair true (Pair (req-v "GET" 1 (Nil)) full)) false)
              (Cons
                (Pair (Pair false (Pair (req-v "GET" 1 conn-close) full)) false)
                (Cons
                  (Pair
                    (Pair false
                      (Pair
                        (req-v "GET"
                          1
                          (Cons (Pair "connection" "keep-alive, Close") (Nil)))
                        full))
                    false)
                  (Cons
                    (Pair
                      (Pair false
                        (Pair (req-v "GET" 1 (Nil))
                          (with-header "Connection" "close" full)))
                      false)
                    (Cons
                      (Pair
                        (Pair false
                          (Pair (req-v "GET" 1 (Nil))
                            (with-header "Connection" "keep-alive" full)))
                        true)
                      (Cons
                        (Pair (Pair false (Pair (req-v "GET" 0 (Nil)) full))
                          false)
                        (Cons
                          (Pair
                            (Pair false (Pair (req-v "GET" 0 conn-keep) full))
                            true)
                          (Cons
                            (Pair
                              (Pair false
                                (Pair
                                  (req-v "GET"
                                    0
                                    (Cons (Pair "CONNECTION" "Keep-Alive")
                                      (Nil)))
                                  full))
                              true)
                            (Cons
                              (Pair
                                (Pair true
                                  (Pair (req-v "GET" 0 conn-keep) full))
                                false)
                              (Cons
                                (Pair
                                  (Pair false
                                    (Pair (req-v "GET" 0 conn-keep) chunks))
                                  true)
                                (Cons
                                  (Pair
                                    (Pair false
                                      (Pair (req-v "GET" 1 (Nil)) chunks))
                                    true)
                                  (Cons
                                    (Pair
                                      (Pair false
                                        (Pair (req-v "GET" 0 conn-keep)
                                          (with-header "Connection"
                                            "close"
                                            full)))
                                      false)
                                    (Cons
                                      (Pair
                                        (Pair false
                                          (Pair
                                            (req-v "GET"
                                              1
                                              (Cons (Pair "Connection" "closed")
                                                (Nil)))
                                            full))
                                        true)
                                      (Nil))))))))))))))))))))
