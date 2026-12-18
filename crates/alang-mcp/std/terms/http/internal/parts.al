(namespace http.internal)
(def parts : (forall (a e)
               (-> Url (-> Scheme String Int String String (! e a)) (! e a)))
  (fn (u k)
    (match u
      ((HttpUrl h p path q) (k (Http) h p path q))
      ((HttpsUrl h p path q) (k (Https) h p path q)))))
