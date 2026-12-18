(namespace net)
(def stream-close : (-> Stream (! [io] Unit))
  (fn (s) (match s ((NetPlain c) (tcp-close c)) ((NetTls t) (tls-close t)))))
