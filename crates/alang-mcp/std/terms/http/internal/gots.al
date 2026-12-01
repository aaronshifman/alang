(namespace http.internal)
(def gots (fn (ss) (map (fn (s) (Got (string->bytes s))) ss)))
