(namespace http.internal)
(def print-response
  (fn (r lf)
    (match r
      ((HttpResponse code reason hs body)
        (let ((eol (if lf "\n" "\r\n")))
          (bytes-append
            (string->bytes
              (string-append
                (join eol
                  (Cons
                    (string-append "HTTP/1.1 "
                      (string-append (from-int code)
                        (string-append " " reason)))
                    (map
                      (fn (x)
                        (match x
                          ((Pair k v)
                            (string-append k (string-append ": " v)))))
                      hs)))
                (string-append eol eol)))
            body))))))
