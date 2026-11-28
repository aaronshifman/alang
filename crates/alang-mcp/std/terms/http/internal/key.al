(namespace http.internal)
(def key (fn (u) (match u ((HttpUrl h p _ _) (addr-show (NetAddr h p))))))
