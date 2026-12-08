(namespace regex.internal)
(def word? : (-> Int (! [] Bool)) (fn (c) (if (< c 65) (if (>= c 48) (<= c 57) false) (if (<= c 90) true (if (eq c 95) true (if (>= c 97) (<= c 122) false))))))
