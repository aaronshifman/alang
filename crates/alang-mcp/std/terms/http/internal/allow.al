(namespace http.internal)
(def allow : (-> (List String) (! [exn] (List String)))
  (fn (ms)
    (dedup (sort (if (any (fn (m) (eq m "GET")) ms) (Cons "HEAD" ms) ms)))))
