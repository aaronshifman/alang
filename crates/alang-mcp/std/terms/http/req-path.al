(namespace http)
(def req-path : (-> ServerRequest (! [] String))
  (fn (req) (match req ((SrvRequest _ x _ _ _ _ _ _ _) x))))
