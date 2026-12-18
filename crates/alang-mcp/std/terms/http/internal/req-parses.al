(namespace http.internal)
(def req-parses
  (fn (pr split mh mb s want)
    (let ((p (request-parser mh mb)) (b (string->bytes s)))
      (if (eq (feed-req pr (Cons b (Nil)) p) want)
        (if split (eq (feed-req pr (small-pieces b) p) want) true)
        false))))
