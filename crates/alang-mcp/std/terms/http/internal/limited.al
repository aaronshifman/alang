(namespace http.internal)
(def limited
  (fn (pr split lim s want)
    (let ((p (HttpParser false 99 lim #x"" (Head 0 0 (Nil) 0)))
          (b (string->bytes s)))
      (if (eq (feed pr p (Cons b (Nil))) want)
        (if split (eq (feed pr p (small-pieces b)) want) true)
        false))))
