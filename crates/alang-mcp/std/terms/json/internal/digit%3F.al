(namespace json.internal)
(def digit? : (-> Int (! [] Bool)) (fn (c) (if (<= 48 c) (<= c 57) false)))
