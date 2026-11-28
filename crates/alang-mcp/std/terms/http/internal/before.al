(namespace http.internal)
(def before (fn (s sep) (match (string-find s sep) ((Some i) (substring s 0 i)) ((None) s))))
