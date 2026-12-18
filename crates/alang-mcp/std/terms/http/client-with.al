(namespace http)
(def client-with : (-> (Option Bytes) Int Int Int (! [async] Client))
  (fn (extra-ca redirects body per-host)
    (HttpClient extra-ca redirects body per-host (mutex (Nil)))))
