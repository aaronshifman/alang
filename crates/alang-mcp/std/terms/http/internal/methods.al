(namespace http.internal)
(def methods
  (Cons "GET"
    (Cons "POST"
      (Cons "PUT"
        (Cons "DELETE" (Cons "PATCH" (Cons "HEAD" (Cons "OPTIONS" (Nil)))))))))
