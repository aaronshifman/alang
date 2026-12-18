(namespace http)
(def req-body : (-> ServerRequest (! [] Bytes))
  (fn (req) (match req ((SrvRequest _ _ _ _ _ x _ _ _) x))))
