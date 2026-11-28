(namespace http.internal)
(def run (fn (p) (match (step p) ((Left q) (run q)) ((Right s) s))))
