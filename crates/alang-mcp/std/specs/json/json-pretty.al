(namespace json)
(spec json-pretty : (-> Int Json (! [exn] (Result String JsonError)))
  (prop clamped
    (fn (k j)
      (let ((a (JArr (Cons j (Nil)))))
        (eq (json-pretty (+ 10 (bit-and k 63)) a) (json-pretty 10 a)))))
  (prop clamped-at-10
    (fn ()
      (eq (json-pretty 12 (JArr (Cons (JInt 1) (Nil))))
        (Ok "[\n          1\n]"))))
  (prop compact-below-zero
    (fn (k j) (eq (json-pretty (- 0 (bit-and k 7)) j) (json-print j))))
  (prop example
    (fn ()
      (eq
        (json-pretty 2
          (JObj
            (Cons (Pair "a" (JArr (Cons (JInt 1) (Cons (JInt 2) (Nil)))))
              (Cons (Pair "b" (JObj (Nil))) (Nil)))))
        (Ok "{\n  \"a\": [\n    1,\n    2\n  ],\n  \"b\": {}\n}"))))
  (prop indent-3
    (fn ()
      (eq
        (json-pretty 3
          (JObj
            (Cons
              (Pair "a"
                (JArr (Cons (JObj (Cons (Pair "b" (JInt 1)) (Nil))) (Nil))))
              (Nil))))
        (Ok "{\n   \"a\": [\n      {\n         \"b\": 1\n      }\n   ]\n}"))))
  (prop is-model
    (fn (k j)
      (let ((w (+ 1 (bit-and k 7))))
        (match (json-pretty w j)
          ((Ok t) (eq t (pretty-model (repeat w " ") "" j)))
          ((Err _) (not (finite? j)))))))
  (prop layout-only
    (fn (k j)
      (let ((w (+ 1 (bit-and k 7))))
        (eq
          (match (json-pretty w j)
            ((Ok t) (Ok (strip-layout t)))
            ((Err e) (Err e)))
          (json-print j)))))
  (prop nested
    (fn ()
      (eq
        (json-pretty 1
          (JArr
            (Cons
              (JObj
                (Cons (Pair "k" (JArr (Cons (JStr "x\n") (Nil))))
                  (Cons (Pair "l" (JNull)) (Nil))))
              (Cons (JArr (Nil)) (Cons (JFloat 1.5) (Nil))))))
        (Ok
          "[\n {\n  \"k\": [\n   \"x\\n\"\n  ],\n  \"l\": null\n },\n [],\n 1.5\n]"))))
  (prop non-finite
    (fn (k)
      (eq
        (json-pretty 2
          (JArr
            (Cons (JInt 1)
              (Cons (JObj (Cons (Pair "x" (JFloat (non-finite k))) (Nil)))
                (Nil)))))
        (Err (JsonError -1 "cannot print NaN or infinity at $[1].x")))))
  (prop scalar (fn () (eq (json-pretty 4 (JStr "a")) (Ok "\"a\"")))))
