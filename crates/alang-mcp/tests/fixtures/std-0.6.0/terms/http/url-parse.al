(namespace http)
(def url-parse : (-> String (! [exn] (Result Url HttpError))) (fn (s) (Ok (HttpUrl s 80 "/" ""))))
