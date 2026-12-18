(namespace http.internal)
(spec check-request : (-> Request (! [exn] (Option String)))
  (prop examples
    (fn ()
      (let ((u (HttpUrl "h" 80 "/" "")))
        (all (fn (p) (match p ((Pair r e) (eq (check-request r) e))))
          (Cons (Pair (HttpRequest "GET" u (Nil) #x"0d0a") (None))
            (Cons
              (Pair
                (HttpRequest "M-SEARCH"
                  u
                  (Cons (Pair "X-Y_z~" "a\tb") (Nil))
                  #x"")
                (None))
              (Cons
                (Pair
                  (HttpRequest "GET / HTTP/1.1\r\nX: y\r\n\r\nGET" u (Nil) #x"")
                  (Some "the method is not a token"))
                (Cons
                  (Pair (HttpRequest "" u (Nil) #x"")
                    (Some "the method is not a token"))
                  (Cons
                    (Pair
                      (HttpRequest "G T"
                        u
                        (Cons (Pair "X\r\nY" "1") (Nil))
                        #x"")
                      (Some "the method is not a token"))
                    (Cons
                      (Pair
                        (HttpRequest "GET"
                          u
                          (Cons (Pair "X\r\nY" "1") (Nil))
                          #x"")
                        (Some "a header name is not a token"))
                      (Cons
                        (Pair
                          (HttpRequest "GET"
                            u
                            (Cons (Pair "X" "a\r\nEvil: 1") (Nil))
                            #x"")
                          (Some
                            "the value of header X holds a control character"))
                        (Cons
                          (Pair
                            (HttpRequest "GET"
                              (HttpUrl "h\r\nX: 1" 80 "/" "")
                              (Nil)
                              #x"")
                            (Some "the url's host or port is not valid"))
                          (Cons
                            (Pair
                              (HttpRequest "GET"
                                (HttpUrl "" 80 "/" "")
                                (Nil)
                                #x"")
                              (Some "the url's host or port is not valid"))
                            (Cons
                              (Pair
                                (HttpRequest "GET"
                                  (HttpUrl "h" 65536 "/" "")
                                  (Nil)
                                  #x"")
                                (Some "the url's host or port is not valid"))
                              (Cons
                                (Pair
                                  (HttpRequest "GET"
                                    (HttpUrl "[::1]" 80 "/" "")
                                    (Nil)
                                    #x"")
                                  (Some "the url's host or port is not valid"))
                                (Cons
                                  (Pair
                                    (HttpRequest "GET"
                                      (HttpUrl "::1" 80 "/a b" "")
                                      (Nil)
                                      #x"")
                                    (Some
                                      "the url's path or query holds a control byte, space or DEL"))
                                  (Cons
                                    (Pair
                                      (HttpRequest "GET"
                                        (HttpUrl "h" 80 "/" "q\r\nX: 1")
                                        (Nil)
                                        #x"")
                                      (Some
                                        "the url's path or query holds a control byte, space or DEL"))
                                    (Cons
                                      (Pair
                                        (HttpRequest "G\tT"
                                          (HttpUrl "h\r" 80 "/ " "")
                                          (Nil)
                                          #x"")
                                        (Some "the method is not a token"))
                                      (Cons
                                        (Pair
                                          (HttpRequest "GET"
                                            (HttpUrl "h\r" 80 "/ " "")
                                            (Nil)
                                            #x"")
                                          (Some
                                            "the url's host or port is not valid"))
                                        (Cons
                                          (Pair
                                            (HttpRequest "GET"
                                              (HttpUrl "h" 80 "/ " "")
                                              (Cons (Pair "X Y" "1") (Nil))
                                              #x"")
                                            (Some
                                              "the url's path or query holds a control byte, space or DEL"))
                                          (Cons
                                            (Pair
                                              (HttpRequest "GET"
                                                (HttpUrl "::1" 0 "/é" "?x")
                                                (Cons (Pair "X" "a\tb é") (Nil))
                                                #x"")
                                              (None))
                                            (Cons
                                              (Pair
                                                (HttpRequest "GET"
                                                  (HttpsUrl "::1" 443 "/" "")
                                                  (Nil)
                                                  #x"")
                                                (None))
                                              (Cons
                                                (Pair
                                                  (HttpRequest "GET"
                                                    (HttpsUrl "h" 65536 "/" "")
                                                    (Nil)
                                                    #x"")
                                                  (Some
                                                    "the url's host or port is not valid"))
                                                (Cons
                                                  (Pair
                                                    (HttpRequest "GET"
                                                      (HttpsUrl "h"
                                                        443
                                                        "/a b"
                                                        "")
                                                      (Nil)
                                                      #x"")
                                                    (Some
                                                      "the url's path or query holds a control byte, space or DEL"))
                                                  (Nil)))))))))))))))))))))))))
  (prop prints-clean
    (fn (sec m h n ps q path hs b raw)
      (let ((u
              (if raw
                (url-of (if sec (Https) (Http)) h n path q)
                (as-url sec (string-append "h" m) n ps q))))
        (let ((r
                (if raw
                  (HttpRequest m u hs b)
                  (HttpRequest (as-token m)
                    u
                    (map
                      (fn (p)
                        (match p ((Pair k v) (Pair (as-token k) (as-value v)))))
                      hs)
                    b))))
          (match (check-request r)
            ((None)
              (let ((ls (request-lines r)))
                (if (all
                      (fn (l)
                        (if (is-some (string-find "\r" l))
                          false
                          (is-none (string-find "\n" l))))
                      ls)
                  (eq (print-request r)
                    (bytes-append
                      (string->bytes
                        (string-append (join "\r\n" ls) "\r\n\r\n"))
                      b))
                  false)))
            ((Some _) raw))))))
  (prop refuses
    (fn (sec m n ps q hs k v c i)
      (let ((u (as-url sec "h" n ps q))
            (meth (as-token m))
            (good
              (map
                (fn (p) (match p ((Pair a b) (Pair (as-token a) (as-value b)))))
                hs))
            (name (as-token k))
            (val (as-value v)))
        (parts u
          (fn (us uh up upath uq)
            (all (fn (r) (is-some (check-request r)))
              (Cons (HttpRequest (inject meth (bad-name-char c) i) u good #x"")
                (Cons
                  (HttpRequest meth
                    u
                    (append good
                      (Cons (Pair (inject name (bad-name-char c) i) val) (Nil)))
                    #x"")
                  (Cons
                    (HttpRequest meth
                      u
                      (Cons (Pair name (inject val (bad-value-char c) i)) good)
                      #x"")
                    (Cons
                      (HttpRequest meth
                        (url-of us (inject uh (bad-url-char c) i) up upath uq)
                        good
                        #x"")
                      (Cons
                        (HttpRequest meth
                          (url-of us uh up (inject upath (bad-url-char c) i) uq)
                          good
                          #x"")
                        (Cons
                          (HttpRequest meth
                            (url-of us
                              uh
                              up
                              upath
                              (inject uq (bad-url-char c) i))
                            good
                            #x"")
                          (Nil))))))))))))))
