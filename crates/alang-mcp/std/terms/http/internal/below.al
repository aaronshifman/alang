(namespace http.internal)
(def below (fn (n m) (% (if (< n 0) (- -1 n) n) m)))
