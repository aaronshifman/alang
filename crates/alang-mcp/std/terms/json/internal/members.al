(namespace json.internal)
(def members : (-> String
                 Bytes
                 Int
                 Int
                 (List (Pair String Json))
                 Bool
                 (! [exn div] (Result (Pair Json Int) JsonError)))
  (fn (s b d i acc first)
    (let ((c (bytes-get i b)))
      (if (if first (eq c 125) false)
        (Ok (Pair (JObj (Nil)) (+ i 1)))
        (if (not (eq c 34))
          (fail i "expected a string key")
          (match (str-go s b (+ i 1) (+ i 1) (Nil))
            ((Err e) (Err e))
            ((Ok (Pair key k))
              (let ((k2 (ws b k)))
                (if (not (eq (bytes-get k2 b) 58))
                  (fail k2 "expected ':'")
                  (match (value s b d (ws b (+ k2 1)))
                    ((Err e) (Err e))
                    ((Ok (Pair v k3))
                      (let ((k4 (ws b k3)))
                        (match (bytes-get k4 b)
                          (44
                            (members s
                              b
                              d
                              (ws b (+ k4 1))
                              (Cons (Pair key v) acc)
                              false))
                          (125
                            (Ok
                              (Pair (JObj (reverse (Cons (Pair key v) acc)))
                                (+ k4 1))))
                          (_ (fail k4 "expected ',' or '}'")))))))))))))))
