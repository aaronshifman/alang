(namespace http.internal)
(def before
  (fn (s sep)
    (match (string-find sep s) ((Some i) (substring 0 i s)) ((None) s))))
