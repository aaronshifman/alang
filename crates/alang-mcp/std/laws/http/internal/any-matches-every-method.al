(namespace http.internal)
(law any-matches-every-method
  (fn (w m)
    (let ((s (string-append "/" (word w))) (method (word m)))
      (eq (pick method s (routes (Cons (route-any s (tag 1)) (Nil))))
        (Chose 0 (Nil))))))
