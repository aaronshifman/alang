(namespace json.internal)
(def elems : (-> String
               Bytes
               Int
               Int
               (List Json)
               Bool
               (! [exn div] (Result (Pair Json Int) JsonError)))
  (fn (s b d i acc first)
    (if (if first (eq (bytes-get i b) 93) false)
      (Ok (Pair (JArr (Nil)) (+ i 1)))
      (match (value s b d i)
        ((Err e) (Err e))
        ((Ok (Pair v k))
          (let ((k2 (ws b k)))
            (match (bytes-get k2 b)
              (44 (elems s b d (ws b (+ k2 1)) (Cons v acc) false))
              (93 (Ok (Pair (JArr (reverse (Cons v acc))) (+ k2 1))))
              (_ (fail k2 "expected ',' or ']'")))))))))
