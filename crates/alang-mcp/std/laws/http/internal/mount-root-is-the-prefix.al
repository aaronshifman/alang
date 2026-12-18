(namespace http.internal)
(law mount-root-is-the-prefix
  (fn ()
    (eq
      (pick "GET"
        "/api"
        (mount "/api"
          (routes (Cons (route-get "/" (tag 1)) (Nil)))
          (routes (Nil))))
      (Chose 0 (Nil)))))
