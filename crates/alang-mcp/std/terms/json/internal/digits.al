(namespace json.internal)
(def digits : (-> Bytes Int (! [exn div] Int)) (fn (b i) (let ((c (bytes-get i b))) (if (if (<= 48 c) (<= c 57) false) (digits b (+ i 1)) i))))
