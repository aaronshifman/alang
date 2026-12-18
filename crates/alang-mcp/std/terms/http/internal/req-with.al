(namespace http.internal)
(def req-with
  (fn (hs qs ps r)
    (match r
      ((SrvRequest m p q _ _ b peer v _)
        (SrvRequest m p q qs hs b peer v ps)))))
