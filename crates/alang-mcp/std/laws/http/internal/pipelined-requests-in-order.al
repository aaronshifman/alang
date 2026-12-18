(namespace http.internal)
(law pipelined-requests-in-order
  (fn (ws cuts)
    (let ((ps (map (fn (w) (string-append "/" (word w))) (take 4 ws))))
      (let ((input (string->bytes (join "" (map get-text ps)))))
        (eq
          (run-conn
            (map (fn (b) (Got b))
              (filter (fn (b) (> (bytes-length b) 0)) (cut-into input cuts)))
            echo)
          (Pair
            (fold bytes-append #x"" (map (fn (p) (expect-text 200 p false)) ps))
            (Nil)))))))
