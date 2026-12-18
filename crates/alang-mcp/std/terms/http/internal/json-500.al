(namespace http.internal)
(def json-500
  (fn (r)
    (resp-is r
      500
      (text-type "text/plain")
      (string->bytes "cannot encode JSON"))))
