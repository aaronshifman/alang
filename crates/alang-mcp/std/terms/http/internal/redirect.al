(namespace http.internal)
(def redirect
  (fn (code req hs)
    (if (any (fn (k) (eq k code))
          (Cons 301 (Cons 302 (Cons 303 (Cons 307 (Cons 308 (Nil)))))))
      (match (header-get "location" hs)
        ((None) (None))
        ((Some loc)
          (match req
            ((HttpRequest m u rhs body)
              (Some
                (match (url-resolve u loc)
                  ((Err e) (Err e))
                  ((Ok next)
                    (if (if (eq (scheme u) "https")
                          (eq (scheme next) "http")
                          false)
                      (Err (InsecureRedirect))
                      (let ((to-get
                              (if (eq code 303)
                                (not (eq m "HEAD"))
                                (if (if (eq code 301) true (eq code 302))
                                  (eq m "POST")
                                  false)))
                            (creds
                              (if (eq (origin u) (origin next))
                                (Nil)
                                (Cons "authorization"
                                  (Cons "proxy-authorization"
                                    (Cons "cookie" (Nil)))))))
                        (let ((kept (without (Cons "host" creds) rhs)))
                          (if to-get
                            (Ok
                              (HttpRequest "GET"
                                next
                                (without
                                  (Cons "content-length"
                                    (Cons "content-type"
                                      (Cons "transfer-encoding" (Nil))))
                                  kept)
                                #x""))
                            (Ok (HttpRequest m next kept body)))))))))))))
      (None))))
