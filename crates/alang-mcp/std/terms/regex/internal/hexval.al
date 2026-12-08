(namespace regex.internal)
(def hexval : (-> Int (! [] Int)) (fn (c) (if (digit? c) (- c 48) (if (if (>= c 97) (<= c 102) false) (- c 87) (if (if (>= c 65) (<= c 70) false) (- c 55) -1)))))
