(namespace http.internal)
(law mount-prefixes
  (fn (w v)
    (let ((p (string-append "/" (word w))) (q (string-append "/" (word v))))
      (let ((sub
              (routes
                (Cons (route-get q (tag 1))
                  (Cons (route-get "/:z" (tag 2)) (Nil))))))
        (eq (pick "GET" (string-append p q) (mount p sub (routes (Nil))))
          (pick "GET" q sub))))))
