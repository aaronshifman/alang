(namespace http.internal)
(def check-headers
  (fn (hs)
    (match hs
      ((Nil) (None))
      ((Cons (Pair k v) r)
        (if (token? k)
          (if (all value-char? (chars v))
            (check-headers r)
            (Some
              (string-append "the value of header "
                (string-append k " holds a control character"))))
          (Some "a header name is not a token"))))))
