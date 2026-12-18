(namespace http.internal)
(def chunk-size : (-> Bytes Int (! [exn] (Option (Option Int))))
  (fn (l room) (number 16 (trim-ows (before (decode l) ";")) room)))
