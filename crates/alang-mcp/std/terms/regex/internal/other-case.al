(namespace regex.internal)
(def other-case : (-> Int (! [] Int)) (fn (c) (if (if (>= c 65) (<= c 90) false) (+ c 32) (if (if (>= c 97) (<= c 122) false) (- c 32) c))))
