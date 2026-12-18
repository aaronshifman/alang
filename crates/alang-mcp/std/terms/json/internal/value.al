(namespace json.internal)
(def value : (-> String
               Bytes
               Int
               Int
               (! [exn div] (Result (Pair Json Int) JsonError)))
  (fn (s b d i)
    (match (bytes-get i b)
      (123
        (if (>= d 512)
          (fail i "nesting deeper than 512")
          (members s b (+ d 1) (ws b (+ i 1)) (Nil) true)))
      (91
        (if (>= d 512)
          (fail i "nesting deeper than 512")
          (elems s b (+ d 1) (ws b (+ i 1)) (Nil) true)))
      (34
        (match (str-go s b (+ i 1) (+ i 1) (Nil))
          ((Err e) (Err e))
          ((Ok (Pair t k)) (Ok (Pair (JStr t) k)))))
      (116 (word b i true-bytes (JBool true)))
      (102 (word b i false-bytes (JBool false)))
      (110 (word b i null-bytes (JNull)))
      (45 (number s b i))
      (c
        (if (digit? c)
          (number s b i)
          (fail i
            (if (end? b i)
              "unexpected end of input"
              "unexpected character")))))))
