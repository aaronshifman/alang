(namespace http.internal)
(law methods-filter-before-precedence
  (fn (w)
    (let ((s (word w)))
      (eq
        (pick "GET"
          (string-append "/u/" s)
          (routes
            (Cons (route-post (string-append "/u/" s) (tag 1))
              (Cons (route-get "/u/:id" (tag 2)) (Nil)))))
        (Chose 1 (Cons (Pair "id" s) (Nil)))))))
