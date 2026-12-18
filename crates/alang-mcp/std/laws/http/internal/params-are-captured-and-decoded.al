(namespace http.internal)
(law params-are-captured-and-decoded
  (fn (w v)
    (let ((a (word w)) (b (word v)))
      (eq
        (pick "GET"
          (string-append "/u/" (string-append a (string-append "%20/p/" b)))
          (routes (Cons (route-get "/u/:id/p/:pid" (tag 1)) (Nil))))
        (Chose 0
          (Cons (Pair "id" (string-append a " "))
            (Cons (Pair "pid" b) (Nil))))))))
