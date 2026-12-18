(namespace json.internal)
(def word : (-> Bytes
              Int
              Bytes
              Json
              (! [exn] (Result (Pair Json Int) JsonError)))
  (fn (b i w v)
    (let ((k (+ i (bytes-length w))) (n (- (bytes-length b) 1)))
      (if (<= k n)
        (if (eq (bytes-slice i k b) w)
          (Ok (Pair v k))
          (fail i "unexpected character"))
        (if (eq (bytes-slice i n b) (bytes-slice 0 (- n i) w))
          (fail n "unexpected end of input")
          (fail i "unexpected character"))))))
