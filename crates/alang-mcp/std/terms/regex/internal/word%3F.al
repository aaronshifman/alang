(namespace regex.internal)
(def word? : (-> Int (! [] Bool)) (fn (c) (in-class? false word-ranges c)))
