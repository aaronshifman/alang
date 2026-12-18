(namespace http.internal)
(def expect-text
  (fn (code body close)
    (string->bytes
      (string-append "HTTP/1.1 "
        (string-append (from-int code)
          (string-append " "
            (string-append (reason code)
              (string-append
                "\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: "
                (string-append (from-int (bytes-length (string->bytes body)))
                  (string-append (if close "\r\nConnection: close" "")
                    (string-append "\r\n\r\n" body)))))))))))
