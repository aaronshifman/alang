(namespace json.internal)
(def number-rest : (-> String
                     Bytes
                     Int
                     Bool
                     Int
                     (! [exn] (Result (Pair Json Int) JsonError)))
  (fn (s b i neg w)
    (let ((c (bytes-get w b)))
      (if (eq c 46)
        (let ((k (digits b (+ w 1))))
          (if (eq k (+ w 1)) (fail k "bad number") (exponent s b i k)))
        (if (if (eq c 101) true (eq c 69))
          (exponent s b i w)
          (match (negated b w (if neg (+ i 1) i) 0)
            ((Some v)
              (if neg
                (Ok (Pair (JInt v) w))
                (if (eq v -4611686018427387904)
                  (float-at s i w)
                  (Ok (Pair (JInt (- 0 v)) w)))))
            ((None) (float-at s i w))))))))
