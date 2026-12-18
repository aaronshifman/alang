(namespace http)
(def req-headers : (-> ServerRequest (! [] (List (Pair String String))))
  (fn (req) (match req ((SrvRequest _ _ _ _ x _ _ _ _) x))))
