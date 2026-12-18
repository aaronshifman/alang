(namespace http.internal)
(def with-peer : (-> (Pair String Int) ServerRequest (! [] ServerRequest))
  (fn (peer req)
    (match req
      ((SrvRequest m p q qs hs b _ v ps)
        (SrvRequest m p q qs hs b peer v ps)))))
