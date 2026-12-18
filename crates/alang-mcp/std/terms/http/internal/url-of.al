(namespace http.internal)
(def url-of : (-> Scheme String Int String String Url)
  (fn (s h p path q)
    (match s ((Http) (HttpUrl h p path q)) ((Https) (HttpsUrl h p path q)))))
