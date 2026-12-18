(namespace http.internal)
(spec reusable : (-> Bool Response Bytes (! [exn] Bool))
  (prop examples
    (fn ()
      (all
        (fn (p)
          (match p
            ((Pair (Pair old (Pair code (Pair hs rest))) r)
              (eq (reusable old (HttpResponse code "R" hs #x"") rest) r))))
        (Cons (Pair (Pair false (Pair 200 (Pair (Nil) #x""))) true)
          (Cons (Pair (Pair false (Pair 200 (Pair (cl "0") #x""))) true)
            (Cons (Pair (Pair false (Pair 404 (Pair chunked #x""))) true)
              (Cons (Pair (Pair false (Pair 200 (Pair (Nil) #x"00"))) false)
                (Cons
                  (Pair
                    (Pair false
                      (Pair 200
                        (Pair (Cons (Pair "Connection" "close") (Nil)) #x"")))
                    false)
                  (Cons
                    (Pair
                      (Pair false
                        (Pair 200
                          (Pair
                            (Cons (Pair "connection" "keep-alive, CLOSE") (Nil))
                            #x"")))
                      false)
                    (Cons
                      (Pair
                        (Pair false
                          (Pair 200
                            (Pair (Cons (Pair "Connection" "keep-alive") (Nil))
                              #x"")))
                        true)
                      (Cons
                        (Pair
                          (Pair false
                            (Pair 200
                              (Pair (Cons (Pair "Connection" "closed") (Nil))
                                #x"")))
                          true)
                        (Cons
                          (Pair
                            (Pair false
                              (Pair 200
                                (Pair (Cons (Pair "X" "close") (Nil)) #x"")))
                            true)
                          (Cons
                            (Pair
                              (Pair false
                                (Pair 200
                                  (Pair (append chunked (cl "5")) #x"")))
                              false)
                            (Cons
                              (Pair
                                (Pair false
                                  (Pair 200
                                    (Pair
                                      (Cons (Pair "content-length" "5")
                                        (Cons
                                          (Pair "transfer-encoding" "chunked")
                                          (Nil)))
                                      #x"")))
                                false)
                              (Cons
                                (Pair (Pair false (Pair 101 (Pair (Nil) #x"")))
                                  false)
                                (Cons
                                  (Pair
                                    (Pair false (Pair 102 (Pair (Nil) #x"")))
                                    true)
                                  (Cons
                                    (Pair
                                      (Pair false
                                        (Pair 301 (Pair (cl "0") #x"")))
                                      true)
                                    (Cons
                                      (Pair
                                        (Pair true
                                          (Pair 200 (Pair (cl "0") #x"")))
                                        false)
                                      (Cons
                                        (Pair
                                          (Pair true
                                            (Pair 200
                                              (Pair
                                                (Cons
                                                  (Pair "Connection"
                                                    "Keep-Alive")
                                                  (cl "0"))
                                                #x"")))
                                          true)
                                        (Cons
                                          (Pair
                                            (Pair true
                                              (Pair 200
                                                (Pair
                                                  (Cons
                                                    (Pair "Connection"
                                                      "keep-alive, close")
                                                    (Nil))
                                                  #x"")))
                                            false)
                                          (Cons
                                            (Pair
                                              (Pair true
                                                (Pair 200
                                                  (Pair
                                                    (Cons
                                                      (Pair "Connection"
                                                        "keep-alive")
                                                      (Nil))
                                                    #x"00")))
                                              false)
                                            (Cons
                                              (Pair
                                                (Pair true
                                                  (Pair 200
                                                    (Pair
                                                      (Cons
                                                        (Pair "Keep-Alive"
                                                          "timeout=5")
                                                        (Nil))
                                                      #x"")))
                                                false)
                                              (Nil))))))))))))))))))))))))
