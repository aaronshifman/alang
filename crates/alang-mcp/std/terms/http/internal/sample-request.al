(namespace http.internal)
(def sample-request
  (fn (body hs q ps n)
    (HttpRequest (method-of n)
      (HttpUrl "h" 80 (as-path ps) (as-query q))
      (sample-headers hs)
      body)))
