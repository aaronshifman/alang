(namespace regex.internal)
(def digit? : (-> Int (! [] Bool)) (fn (c) (if (>= c 48) (<= c 57) false)))
