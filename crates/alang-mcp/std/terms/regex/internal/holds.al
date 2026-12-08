(namespace regex.internal)
(def holds : (-> Int Int Int Bool (! [] Bool)) (fn (k i n wb) (if (eq k 0) (eq i 0) (if (eq k 1) (eq i n) wb))))
