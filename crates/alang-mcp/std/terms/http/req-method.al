(namespace http)
(def req-method : (-> ServerRequest (! [] String))
  (fn (req) (match req ((SrvRequest x _ _ _ _ _ _ _ _) x))))
