(namespace http.internal)
(def sample-headers
  (fn (hs) (match (sample-response 0 "" hs #x"") ((HttpResponse _ _ h _) h))))
