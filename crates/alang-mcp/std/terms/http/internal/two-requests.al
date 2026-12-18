(namespace http.internal)
(def two-requests
  (fn (a b)
    (string->bytes
      (string-append "GET /"
        (string-append a
          (string-append " HTTP/1.1\r\nHost: h\r\n\r\nGET /"
            (string-append b " HTTP/1.1\r\nHost: h\r\n\r\n")))))))
