(namespace json)
(law quote-is-model
  (fn (s k)
    (all
      (fn (t)
        (eq (join "" (reverse (quoted "{\"" t "\":" (Nil))))
          (string-append "{" (string-append (quote-model t) ":"))))
      (Cons s
        (Cons
          (string-append (repeat (+ 93 (bit-and k 63)) "x")
            (string-append "\"\n" (string-append s "\t\\")))
          (Nil))))))
