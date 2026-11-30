(namespace json)
(def json-print : (-> Json (! [exn] (Result String JsonError))) (fn (j) (match (bad-path j) ((Some segs) (Err (print-error segs))) ((None) (Ok (join "" (reverse (emit j (Nil)))))))))
