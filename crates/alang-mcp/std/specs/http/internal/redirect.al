(namespace http.internal)
(spec redirect : (-> Int
                   Request
                   (List (Pair String String))
                   (! [exn] (Option (Result Request HttpError))))
  (prop examples (fn () (redirect-examples redirect)))
  (prop not-a-redirect
    (fn (n)
      (let ((code (below n 1000)))
        (if (any (fn (k) (eq k code))
              (Cons 301 (Cons 302 (Cons 303 (Cons 307 (Cons 308 (Nil)))))))
          true
          (eq
            (redirect code
              (HttpRequest "GET" (HttpUrl "h" 80 "/" "") (Nil) #x"")
              (Cons (Pair "Location" "/x") (Nil)))
            (None)))))))
