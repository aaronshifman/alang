(namespace http)
(def client-with : (-> Int Int Int (! [async] Client)) (fn (redirects body per-host) (HttpClient redirects body per-host (mutex (Nil)))))
