(namespace http.internal)
(def path-segs : (-> String (! [exn] (List String)))
  (fn (path) (map (fn (s) (percent-decode false s)) (segments path))))
