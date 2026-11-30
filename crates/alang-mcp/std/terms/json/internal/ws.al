(namespace json.internal)
(def ws : (-> Bytes Int (! [exn div] Int)) (fn (b i) (let ((c (bytes-get i b))) (if (if (eq c 32) true (if (eq c 10) true (if (eq c 13) true (eq c 9)))) (ws b (+ i 1)) i))))
