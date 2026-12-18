(namespace http)
(def url-resolve : (-> Url String (! [exn] (Result Url HttpError)))
  (fn (base ref) (resolve-from base (before ref "#"))))
