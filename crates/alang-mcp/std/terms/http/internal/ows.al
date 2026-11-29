(namespace http.internal)
(def ows (fn (ns) (join "" (map (fn (n) (if (eq (below n 2) 0) " " "\t")) ns))))
