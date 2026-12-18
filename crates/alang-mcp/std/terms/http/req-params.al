(namespace http)
(def req-params : (-> ServerRequest (! [] (List (Pair String String))))
  (fn (req) (match req ((SrvRequest _ _ _ _ _ _ _ _ x) x))))
