(namespace http.internal)
(def srv
  (fn (m path q hs body minor)
    (SrvRequest m path q (query-pairs q) hs body (Pair "" 0) minor (Nil))))
