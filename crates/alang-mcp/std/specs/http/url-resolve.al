(namespace http)
(spec url-resolve : (-> Url String (! [exn] (Result Url HttpError)))
  (prop references
    (fn (sec m n ps q bsec bm bn bps bq r)
      (resolves url-resolve sec m n ps q bsec bm bn bps bq r)))
  (prop rfc-3986 (fn () (url-resolve-examples url-resolve))))
