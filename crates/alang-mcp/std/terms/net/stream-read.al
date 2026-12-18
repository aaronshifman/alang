(namespace net)
(def stream-read : (-> Int Stream (! [io exn] (Result Bytes NetError)))
  (fn (n s)
    (match s ((NetPlain c) (tcp-read n c)) ((NetTls t) (tls-read n t)))))
