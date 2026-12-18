(namespace http.internal)
(law wrong-method-is-405
  (fn (w)
    (let ((s (string-append "/" (word w))))
      (eq
        (pick "DELETE"
          s
          (routes
            (Cons (route-post s (tag 1))
              (Cons (route-get "/:x" (tag 2))
                (Cons (route-post "/:y" (tag 3)) (Nil))))))
        (Wrong (Cons "GET" (Cons "HEAD" (Cons "POST" (Nil)))))))))
