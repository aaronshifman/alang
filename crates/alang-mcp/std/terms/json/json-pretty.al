(namespace json)
(def json-pretty : (-> Int Json (! [exn] (Result String JsonError))) (fn (indent j) (if (<= indent 0) (json-print j) (match (bad-path j) ((Some segs) (Err (print-error segs))) ((None) (Ok (join "" (reverse (pretty (repeat indent " ") "\n" j (Nil))))))))))
