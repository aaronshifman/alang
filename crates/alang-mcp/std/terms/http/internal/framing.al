(namespace http.internal)
(def framing (fn (hd mx code hs) (if (if hd true (if (eq code 101) true (if (eq code 204) true (eq code 304)))) (Ok (Sized 0)) (match (reverse (filter (fn (s) (not (eq s ""))) (fields hs "transfer-encoding"))) ((Cons c _) (if (eq (lower c) "chunked") (Ok (ChunkLine 0)) (Ok (UntilClose)))) ((Nil) (sized mx (fields hs "content-length")))))))
