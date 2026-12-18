(namespace http.internal)
(def with-authority : (-> String
                        (List (Pair String String))
                        (! [exn] (List (Pair String String))))
  (fn (a hs)
    (let ((host? (fn (h) (match h ((Pair k _) (eq (lower k) "host"))))))
      (if (any host? hs)
        (map (fn (h) (if (host? h) (match h ((Pair k _) (Pair k a))) h)) hs)
        (append hs (Cons (Pair "Host" a) (Nil)))))))
