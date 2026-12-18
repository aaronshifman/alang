(namespace http.internal)
(def parses
  (fn (pr split method mx s want)
    (let ((p (response-parser method mx)) (b (string->bytes s)))
      (if (eq (feed pr p (Cons b (Nil))) want)
        (if split (eq (feed pr p (small-pieces b)) want) true)
        false))))
