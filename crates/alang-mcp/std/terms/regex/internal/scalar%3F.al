(namespace regex.internal)
(def scalar? : (-> Int (! [] Bool)) (fn (v) (if (if (>= v 0) (<= v max-scalar) false) (if (< v 55296) true (> v 57343)) false)))
