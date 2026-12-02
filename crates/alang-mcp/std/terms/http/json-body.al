(namespace http)
(def json-body : (-> ServerRequest (! [exn] (Result Json JsonError))) (fn (req) (match (bytes->string (req-body req)) ((Some s) (json-parse s)) ((None) (Err (JsonError 0 "body is not UTF-8"))))))
