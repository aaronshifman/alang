(namespace http.internal)
(def chunk-size (fn (l room) (number 16 (trim-ows (before (decode l) ";")) room)))
