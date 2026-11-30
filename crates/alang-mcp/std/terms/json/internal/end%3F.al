(namespace json.internal)
(def end? : (-> Bytes Int (! [] Bool)) (fn (b i) (>= (+ i 1) (bytes-length b))))
