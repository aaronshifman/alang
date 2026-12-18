(namespace http.internal)
(def scheme : (-> Url (! [] String))
  (fn (u) (match u ((HttpUrl _ _ _ _) "http") ((HttpsUrl _ _ _ _) "https"))))
