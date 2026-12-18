(namespace http)
(def req-raw-query : (-> ServerRequest (! [] String))
  (fn (req) (match req ((SrvRequest _ _ x _ _ _ _ _ _) x))))
