(namespace http.internal)
(def max-connections : (-> ServerOpts (! [] Int))
  (fn (o) (match o ((ServerOpts _ _ _ _ x) x))))
