(namespace http)
(def client-with (fn (redirects body per-host) (HttpClient redirects body per-host (mutex (Nil)))))
