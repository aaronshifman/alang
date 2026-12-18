(namespace net)
(def stream-write : (-> Bytes Stream (! [io exn] (Result Unit NetError)))
  (fn (b s)
    (match s ((NetPlain c) (tcp-write b c)) ((NetTls t) (tls-write b t)))))
