(namespace http.internal)
(def log-quietly : (-> String (! [io] Unit))
  (fn (line) (match (catch-fault (fn () (eprintln line))) (_ unit))))
