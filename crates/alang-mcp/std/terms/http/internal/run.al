(namespace http.internal)
(def run : (-> HttpParser (! [exn div] HttpStep))
  (fn (p) (match (step p) ((Left q) (run q)) ((Right s) s))))
