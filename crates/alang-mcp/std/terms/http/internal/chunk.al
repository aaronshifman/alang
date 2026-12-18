(namespace http.internal)
(def chunk
  (fn (body cuts trailers lf ext)
    (let ((eol (if lf "\n" "\r\n")))
      (bytes-append
        (fold bytes-append
          #x""
          (map
            (fn (piece)
              (bytes-append
                (string->bytes
                  (string-append (hex (bytes-length piece) lf)
                    (string-append (if ext " ;a=b" "") eol)))
                (bytes-append piece (string->bytes eol))))
            (cut-into body cuts)))
        (string->bytes
          (string-append "0"
            (string-append eol
              (string-append
                (join ""
                  (map
                    (fn (x)
                      (match x
                        ((Pair k v)
                          (string-append k
                            (string-append ":" (string-append v eol))))))
                    trailers))
                eol))))))))
