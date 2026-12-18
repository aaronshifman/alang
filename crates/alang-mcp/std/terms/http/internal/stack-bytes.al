(namespace http.internal)
(def stack-bytes : (-> (List (Pair Int Bytes)) (! [] Bytes))
  (fn (st)
    (fold (fn (acc p) (match p ((Pair _ y) (bytes-append y acc)))) #x"" st)))
