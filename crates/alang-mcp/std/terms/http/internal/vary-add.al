(namespace http.internal)
(def vary-add : (forall (e)
                  (-> String (ServerResponse e) (! [exn] (ServerResponse e))))
  (fn (name r)
    (let ((vs
            (filter (fn (v) (not (eq v "")))
              (concat-map
                (fn (p)
                  (match p
                    ((Pair k v)
                      (if (eq (lower k) "vary")
                        (map trim-ows (split "," v))
                        (Nil)))))
                (resp-headers r)))))
      (if (any
            (fn (v)
              (any (fn (x) (eq (lower v) x))
                (Cons (lower name) (Cons "*" (Nil)))))
            vs)
        r
        (with-header "Vary" (join ", " (append vs (Cons name (Nil)))) r)))))
