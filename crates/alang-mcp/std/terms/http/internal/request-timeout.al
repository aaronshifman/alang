(namespace http.internal)
(def request-timeout : (-> ServerOpts (! [] Int))
  (fn (o) (match o ((ServerOpts _ _ x _ _) x))))
