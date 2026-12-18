(namespace http.internal)
(def get-text
  (fn (p)
    (string-append "GET " (string-append p " HTTP/1.1\r\nHost: h\r\n\r\n"))))
