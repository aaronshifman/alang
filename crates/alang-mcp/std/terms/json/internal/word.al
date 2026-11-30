(namespace json.internal)
(def word : (-> Bytes Int String Json (! [exn] (Result (Pair Json Int) JsonError))) (fn (b i w v) (let ((k (+ i (string-length w)))) (if (if (< k (bytes-length b)) (eq (bytes-slice i k b) (string->bytes w)) false) (Ok (Pair v k)) (fail i "unexpected character")))))
