(namespace http.internal)
(def before (fn (s sep) (match (string-find s sep) ((Some i) (substring 0 i s)) ((None) s))))
