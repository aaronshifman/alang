(namespace http.internal)
(law respond-timeout-covers-the-head
  (fn ()
    (let ((h
            (fn (before)
              (http-handler
                (fn (req)
                  (let ((u (sleep before)) (u (write #x"61")) (u (sleep 50)))
                    (write #x"62")))))))
      (all (fn (x) x)
        (Cons (eq (resp-status ((timeout-each 10 (h 50)) (get "/"))) 504)
          (Cons (resp-is ((timeout-each 10 (h 0)) (get "/")) 200 (Nil) #x"6162")
            (Nil)))))))
