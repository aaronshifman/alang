(namespace http.internal)
(def normalized (fn (u) (match u ((HttpUrl h p path q) (HttpUrl h p (remove-dots path) q)))))
