(namespace json.internal)
(def number : (-> String Bytes Int (! [exn] (Result (Pair Json Int) JsonError))) (fn (s b i) (let ((neg (eq (bytes-get i b) 45))) (let ((a (if neg (+ i 1) i))) (let ((c0 (bytes-get a b))) (if (if (<= 48 c0) (<= c0 57) false) (fraction s b i neg (if (eq c0 48) (+ a 1) (digits b a))) (fail i "bad number")))))))
