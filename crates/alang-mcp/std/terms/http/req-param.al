(namespace http)
(def req-param : (-> String ServerRequest (! [] (Option String)))
  (fn (name req) (first-named name (req-params req))))
