(namespace http.internal)
(def content-type : (-> String (! [exn] String))
  (fn (p)
    (match (option-map lower (path-ext p))
      ((Some x)
        (unwrap-or "application/octet-stream"
          (option-map (fn (e) (match e ((Pair _ t) t)))
            (find (fn (e) (match e ((Pair k _) (eq k x)))) content-types))))
      ((None) "application/octet-stream"))))
