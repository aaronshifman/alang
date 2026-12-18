(namespace http.internal)
(spec request-target : (-> String
                         String
                         (! [exn]
                           (Result (Pair (Option String) (Pair String String))
                             Unit)))
  (prop examples
    (fn ()
      (let ((origin (fn (path q) (Ok (Pair (None) (Pair path q)))))
            (abs (fn (a path q) (Ok (Pair (Some a) (Pair path q))))))
        (all
          (fn (x) (match x ((Pair (Pair m t) r) (eq (request-target m t) r))))
          (Cons (Pair (Pair "GET" "/") (origin "/" ""))
            (Cons (Pair (Pair "GET" "/a?b=c?d") (origin "/a" "b=c?d"))
              (Cons (Pair (Pair "GET" "/a?") (origin "/a" ""))
                (Cons (Pair (Pair "OPTIONS" "*") (origin "*" ""))
                  (Cons (Pair (Pair "GET" "*") (Err unit))
                    (Cons (Pair (Pair "options" "*") (Err unit))
                      (Cons (Pair (Pair "OPTIONS" "/x") (origin "/x" ""))
                        (Cons
                          (Pair (Pair "GET" "http://x:8/a?b")
                            (abs "x:8" "/a" "b"))
                          (Cons
                            (Pair (Pair "GET" "HTTPS://x/a") (abs "x" "/a" ""))
                            (Cons
                              (Pair (Pair "GET" "http://x") (abs "x" "/" ""))
                              (Cons
                                (Pair (Pair "GET" "http://x:80/")
                                  (abs "x" "/" ""))
                                (Cons
                                  (Pair (Pair "GET" "http://x:443/")
                                    (abs "x:443" "/" ""))
                                  (Cons
                                    (Pair (Pair "GET" "https://x:80/")
                                      (abs "x:80" "/" ""))
                                    (Cons
                                      (Pair (Pair "GET" "http://[::1]:8/a")
                                        (abs "[::1]:8" "/a" ""))
                                      (Cons
                                        (Pair (Pair "GET" "http://[::1]/")
                                          (abs "[::1]" "/" ""))
                                        (Cons
                                          (Pair (Pair "GET" "ftp://x/")
                                            (Err unit))
                                          (Cons
                                            (Pair (Pair "GET" "x") (Err unit))
                                            (Cons
                                              (Pair (Pair "CONNECT" "h:443")
                                                (Err unit))
                                              (Cons
                                                (Pair (Pair "GET" "")
                                                  (Err unit))
                                                (Cons
                                                  (Pair (Pair "GET" "*x")
                                                    (Err unit))
                                                  (Cons
                                                    (Pair (Pair "GET" "//x/a")
                                                      (origin "//x/a" ""))
                                                    (Cons
                                                      (Pair
                                                        (Pair "OPTIONS"
                                                          "http://x/*")
                                                        (abs "x" "/*" ""))
                                                      (Cons
                                                        (Pair
                                                          (Pair "GET" "/a#b")
                                                          (Err unit))
                                                        (Cons
                                                          (Pair
                                                            (Pair "GET"
                                                              "http://x/a#b")
                                                            (Err unit))
                                                          (Cons
                                                            (Pair
                                                              (Pair "GET"
                                                                "/a?b#")
                                                              (Err unit))
                                                            (Cons
                                                              (Pair
                                                                (Pair "OPTIONS"
                                                                  "*#")
                                                                (Err unit))
                                                              (Nil)))))))))))))))))))))))))))))))
  (prop forms
    (fn (sec ps q)
      (let ((path (as-path ps)) (qq (as-query q)))
        (if (eq (request-target "GET" (target path qq))
              (Ok (Pair (None) (Pair path qq))))
          (eq
            (request-target "PUT"
              (url-show (url-of (if sec (Https) (Http)) "h" 80 path qq)))
            (Ok (Pair (Some (if sec "h:80" "h")) (Pair path qq))))
          false)))))
