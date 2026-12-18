(namespace http.internal)
(law no-match-is-404
  (fn (w)
    (eq
      (pick "GET"
        (string-append "/a/" (word w))
        (routes (Cons (route-get "/b/:x" (tag 1)) (Nil))))
      (NoRoute))))
