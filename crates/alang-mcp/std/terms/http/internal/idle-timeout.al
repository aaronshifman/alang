(namespace http.internal)
(def idle-timeout : (-> ServerOpts (! [] Int))
  (fn (o) (match o ((ServerOpts _ _ _ x _) x))))
