(namespace http)
(def req-query-get : (-> String ServerRequest (! [] (Option String)))
  (fn (name req) (first-named name (req-query req))))
