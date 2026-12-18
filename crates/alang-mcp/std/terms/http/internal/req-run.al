(namespace http.internal)
(def req-run : (-> ReqParser (! [exn div] ReqStep))
  (fn (p) (match (req-step p) ((Left q) (req-run q)) ((Right s) s))))
