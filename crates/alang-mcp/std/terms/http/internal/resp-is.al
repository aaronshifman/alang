(namespace http.internal)
(def resp-is
  (fn (r c hs b)
    (all (fn (x) x)
      (Cons (eq (resp-status r) c)
        (Cons (eq (resp-headers r) hs) (Cons (eq (body-bytes r) b) (Nil)))))))
