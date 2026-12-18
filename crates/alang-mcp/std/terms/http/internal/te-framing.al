(namespace http.internal)
(def te-framing : (-> (List (Pair String String))
                    (! [exn] (Option (Result Frame Unit))))
  (fn (hs)
    (match (reverse
             (filter (fn (s) (not (eq s ""))) (fields hs "transfer-encoding")))
      ((Cons c _)
        (Some (if (eq (lower c) "chunked") (Ok (ChunkLine 0)) (Err unit))))
      ((Nil) (None)))))
