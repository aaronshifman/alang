(namespace http.internal)
(def max-body : (-> ServerOpts (! [] Int))
  (fn (o) (match o ((ServerOpts _ x _ _ _) x))))
