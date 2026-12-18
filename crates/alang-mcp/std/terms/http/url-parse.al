(namespace http)
(def url-parse : (-> String (! [exn] (Result Url HttpError)))
  (fn (s) (parse-absolute (before s "#"))))
