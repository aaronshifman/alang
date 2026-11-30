(namespace json.internal)
(def hexval : (-> Int (! [] Int)) (fn (c) (if (if (<= 48 c) (<= c 57) false) (- c 48) (if (if (<= 97 c) (<= c 102) false) (- c 87) (if (if (<= 65 c) (<= c 70) false) (- c 55) -1)))))
