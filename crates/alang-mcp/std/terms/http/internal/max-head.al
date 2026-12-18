(namespace http.internal)
(def max-head : (-> ServerOpts (! [] Int))
  (fn (o) (match o ((ServerOpts x _ _ _ _) x))))
