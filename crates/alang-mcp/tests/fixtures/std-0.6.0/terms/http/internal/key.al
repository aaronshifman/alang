(namespace http.internal)
(def key (fn (u) (match u ((HttpUrl h p _ _) h))))
