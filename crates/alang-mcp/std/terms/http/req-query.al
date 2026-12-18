(namespace http)
(def req-query : (-> ServerRequest (! [] (List (Pair String String))))
  (fn (req) (match req ((SrvRequest _ _ _ x _ _ _ _ _) x))))
