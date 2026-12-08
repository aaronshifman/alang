(namespace regex.internal)
(def holds : (-> Int Int Int Bool Int (! [] Bool)) (fn (k i n pw next) (if (eq k 0) (eq i 0) (if (eq k 1) (eq i n) (if pw (not (word? next)) (word? next))))))
