(namespace http.internal)
(def chunked-requests-agree
  (fn (pr n hs body cuts trailers lf)
    (let ((eol (if lf "\n" "\r\n"))
          (m (method-of n))
          (all-hs
            (append (Cons (Pair "Host" "h") (sample-headers hs)) chunked)))
      (let ((whole
              (bytes-append
                (string->bytes
                  (string-append
                    (join eol
                      (Cons (string-append m " /c?a=%41 HTTP/1.1")
                        (map
                          (fn (x)
                            (match x
                              ((Pair k v)
                                (string-append k (string-append ": " v)))))
                          all-hs)))
                    (string-append eol eol)))
                (chunk body cuts (sample-headers trailers) lf (not lf))))
            (want
              (ReqDone
                (SrvRequest m
                  "/c"
                  "a=%41"
                  (Cons (Pair "a" "A") (Nil))
                  all-hs
                  body
                  (Pair "" 0)
                  1
                  (Nil))
                #x""))
            (p (request-parser 1000000 1000000)))
        (if (eq (feed-req pr (Cons whole (Nil)) p) want)
          (eq (feed-req pr (cut-into whole cuts) p) want)
          false)))))
