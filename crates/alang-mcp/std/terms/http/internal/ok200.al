(namespace http.internal)
(def ok200 (fn (hs body) (HttpResponse 200 "OK" hs body)))
