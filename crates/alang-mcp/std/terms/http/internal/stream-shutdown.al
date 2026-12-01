(namespace http.internal)
(def stream-shutdown : (-> Stream (! [io exn] (Result Unit NetError))) (fn (s) (match s ((NetPlain c) (tcp-shutdown c)) ((NetTls _) (Ok unit)))))
