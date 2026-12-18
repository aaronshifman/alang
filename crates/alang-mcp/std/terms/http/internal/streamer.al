(namespace http.internal)
(def streamer
  (fn (req)
    (let ((p (req-path req)))
      (stream 200
        "x/y"
        (if (eq p "/f")
          (let ((n (ref 0)))
            (fn ()
              (if (eq (ref-get n) 0)
                (let ((u (ref-set! 1 n))) (Some #x"61"))
                (panic "mid"))))
          (if (eq p "/h")
            (fn () (panic "called"))
            (pieces
              (Cons #x""
                (Cons #x"61"
                  (Cons #x""
                    (Cons (string->bytes "abcdefghijklmnopqrstuvwxyz")
                      (Nil))))))))))))
