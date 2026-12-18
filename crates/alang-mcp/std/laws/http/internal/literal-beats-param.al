(namespace http.internal)
(law literal-beats-param
  (fn (w first)
    (let ((s (word w)))
      (eq
        (pick "GET"
          (string-append "/" s)
          (two first
            (route-get (string-append "/" s) (tag 201))
            (route-get "/:p" (tag 202))))
        (Chose (at first 0) (Nil))))))
