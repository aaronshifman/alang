(namespace http)
(def req-version : (-> ServerRequest (! [] Int))
  (fn (req) (match req ((SrvRequest _ _ _ _ _ _ _ x _) x))))
