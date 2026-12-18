(namespace http.internal)
(law exact-beats-empty-rest
  (fn (w first)
    (let ((s (string-append "/" (word w))))
      (eq
        (pick "GET"
          s
          (two first
            (route-get s (tag 1))
            (route-get (string-append s "/*r") (tag 2))))
        (Chose (at first 0) (Nil))))))
