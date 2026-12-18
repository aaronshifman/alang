(namespace http.internal)
(def request-lines
  (fn (r)
    (match r
      ((HttpRequest m u hs body)
        (parts u
          (fn (s h p path q)
            (let ((has (fn (n) (is-some (header-get n hs))))
                  (k (bytes-length body))
                  (cls (fields hs "content-length")))
              (let ((te (has "transfer-encoding"))
                    (agree
                      (if (is-none (nth 0 cls))
                        false
                        (all (fn (v) (eq (number 10 v k) (Some (Some k))))
                          cls))))
                (let ((given
                        (if (if te false agree)
                          hs
                          (filter
                            (fn (x)
                              (match x
                                ((Pair a _)
                                  (not (eq (lower a) "content-length")))))
                            hs)))
                      (add-cl
                        (if te
                          false
                          (if agree
                            false
                            (if (is-some (nth 0 cls))
                              true
                              (if (> k 0) true (body-method? m)))))))
                  (let ((all-hs
                          (append
                            (if (has "host")
                              (Nil)
                              (Cons
                                (Pair "Host" (host-port h p (default-port s)))
                                (Nil)))
                            (append given
                              (append
                                (if add-cl
                                  (Cons (Pair "Content-Length" (from-int k))
                                    (Nil))
                                  (Nil))
                                (if (has "connection")
                                  (Nil)
                                  (Cons (Pair "Connection" "keep-alive")
                                    (Nil))))))))
                    (Cons
                      (string-append m
                        (string-append " "
                          (string-append (target path q) " HTTP/1.1")))
                      (map
                        (fn (x)
                          (match x
                            ((Pair a b)
                              (string-append a (string-append ": " b)))))
                        all-hs))))))))))))
