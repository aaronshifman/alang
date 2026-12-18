(namespace http.internal)
(def send-pieces : (forall (e)
                     (-> (Io e)
                       ServerRequest
                       Bool
                       (-> Unit (! [div exn | e] (Option Bytes)))
                       (! [div exn | e] Bool)))
  (fn (io req chunked f)
    (match io
      ((Io _ write _ log _)
        (match (catch-fault f)
          ((Ok (Some b))
            (if (eq (bytes-length b) 0)
              (send-pieces io req chunked f)
              (if (write
                    (if chunked
                      (bytes-append
                        (string->bytes
                          (string-append (hex-size (bytes-length b)) "\r\n"))
                        (bytes-append b (string->bytes "\r\n")))
                      b))
                (send-pieces io req chunked f)
                false)))
          ((Ok (None)) (if chunked (write (string->bytes "0\r\n\r\n")) true))
          ((Err (Pair c m))
            (let ((u (log (abort-line (req-method req) (req-path req) c m))))
              false)))))))
