(namespace http.internal)
(def redirect-status? : (-> Int (! [] Bool))
  (fn (code) (any (fn (x) (eq x code)) redirects)))
