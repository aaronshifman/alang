(namespace http.internal)
(def parts (fn (u k) (match u ((HttpUrl h p path q) (k "http" h p path q)) ((HttpsUrl h p path q) (k "https" h p path q)))))
