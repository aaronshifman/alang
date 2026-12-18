(namespace http.internal)
(law mount-keeps-global-precedence
  (fn (w)
    (let ((s (word w)))
      (eq
        (pick "GET"
          (string-append "/api/" s)
          (mount "/api"
            (routes (Cons (route-get "/:p" (tag 1)) (Nil)))
            (routes
              (Cons (route-get (string-append "/api/" s) (tag 2)) (Nil)))))
        (Chose 0 (Nil))))))
