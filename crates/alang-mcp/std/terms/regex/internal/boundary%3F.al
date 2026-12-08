(namespace regex.internal)
(def boundary? : (-> Int Int (! [] Bool)) (fn (prev next) (not (eq (word? prev) (word? next)))))
