(namespace json.internal)
(def exponent : (-> String
                  Bytes
                  Int
                  Int
                  (! [exn] (Result (Pair Json Int) JsonError)))
  (fn (s b i k)
    (let ((c (bytes-get k b)))
      (if (if (eq c 101) true (eq c 69))
        (let ((sg
                (let ((c1 (bytes-get (+ k 1) b)))
                  (if (if (eq c1 43) true (eq c1 45)) (+ k 2) (+ k 1)))))
          (let ((d (bytes-get sg b)))
            (if (digit? d)
              (float-at s i (digits b sg))
              (fail sg "bad number"))))
        (float-at s i k)))))
