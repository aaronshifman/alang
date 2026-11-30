(namespace http.internal)
(def url-of (fn (s h p path q) (if (eq s "https") (HttpsUrl h p path q) (HttpUrl h p path q))))
