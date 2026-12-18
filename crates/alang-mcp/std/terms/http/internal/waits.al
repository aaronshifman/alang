(namespace http.internal)
(def waits
  (fn (pr mx s want)
    (let ((p (response-parser "GET" mx)) (b (string->bytes s)))
      (eq (feed-open pr p (Cons b (Nil))) want))))
