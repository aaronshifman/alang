(namespace http.internal)
(def url-of (fn (s h p path q) (match s ((Http) (HttpUrl h p path q)) ((Https) (HttpsUrl h p path q)))))
