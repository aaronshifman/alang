(namespace http)
(def req-header : (-> String ServerRequest (! [exn] (Option String)))
  (fn (name req) (header-get name (req-headers req))))
