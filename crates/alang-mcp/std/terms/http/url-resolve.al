(namespace http)
(def url-resolve (fn (base ref) (resolve-from base (before ref "#"))))
