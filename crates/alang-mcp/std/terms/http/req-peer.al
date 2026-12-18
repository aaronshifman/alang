(namespace http)
(def req-peer : (-> ServerRequest (! [] (Pair String Int)))
  (fn (req) (match req ((SrvRequest _ _ _ _ _ _ x _ _) x))))
