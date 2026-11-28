(namespace http)
(spec url-resolve : (-> Url String (! [exn] (Result Url HttpError))) (prop references (fn (m n ps q bm bn bps bq r) (resolves url-resolve m n ps q bm bn bps bq r))) (prop rfc-3986 (fn () (url-resolve-examples url-resolve))))
