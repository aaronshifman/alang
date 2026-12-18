(namespace http.internal)
(def without
  (fn (ns hs)
    (filter
      (fn (p)
        (match p
          ((Pair k _) (let ((l (lower k))) (not (any (fn (n) (eq n l)) ns))))))
      hs)))
