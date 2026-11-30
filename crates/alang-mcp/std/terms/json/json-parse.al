(namespace json)
(def json-parse : (-> String (! [exn] (Result Json JsonError))) (fn (s) (let ((b (bytes-append (string->bytes s) #x"00"))) (match (value s b 0 (ws b 0)) ((Err e) (Err e)) ((Ok (Pair v k)) (let ((k2 (ws b k))) (if (end? b k2) (Ok v) (fail k2 "trailing characters"))))))))
