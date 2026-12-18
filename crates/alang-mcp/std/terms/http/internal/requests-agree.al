(namespace http.internal)
(def requests-agree
  (fn (pr n ps q hs body extra cuts)
    (match (sample-request body hs q ps n)
      ((HttpRequest m u hs2 b)
        (parts u
          (fn (_ _ _ path qq)
            (let ((k (bytes-length b))
                  (whole
                    (bytes-append (print-request (HttpRequest m u hs2 b))
                      extra)))
              (let ((want-hs
                      (append (Cons (Pair "Host" "h") hs2)
                        (append
                          (if (if (> k 0) true (body-method? m))
                            (cl (from-int k))
                            (Nil))
                          (Cons (Pair "Connection" "keep-alive") (Nil)))))
                    (p (request-parser 1000000 1000000)))
                (let ((want
                        (ReqDone
                          (SrvRequest m
                            path
                            qq
                            (query-pairs qq)
                            want-hs
                            b
                            (Pair "" 0)
                            1
                            (Nil))
                          extra)))
                  (if (eq (feed-req pr (Cons whole (Nil)) p) want)
                    (eq (feed-req pr (cut-into whole cuts) p) want)
                    false))))))))))
