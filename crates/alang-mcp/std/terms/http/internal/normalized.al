(namespace http.internal)
(def normalized : (-> Url (! [exn] Url))
  (fn (u) (parts u (fn (s h p path q) (url-of s h p (remove-dots path) q)))))
