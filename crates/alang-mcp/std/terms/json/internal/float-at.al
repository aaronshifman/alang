(namespace json.internal)
(def float-at : (-> String Int Int (! [exn] (Result (Pair Json Int) JsonError))) (fn (s i end) (let ((x (match (string->float (substring i end s)) ((Some x) x) ((None) #inf)))) (if (is-finite x) (Ok (Pair (JFloat x) end)) (fail i "number out of range")))))
