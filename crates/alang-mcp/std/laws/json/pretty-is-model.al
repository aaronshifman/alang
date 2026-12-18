(namespace json)
(law pretty-is-model
  (fn (k a b c)
    (let ((w (+ 1 (bit-and k 3))))
      (all
        (fn (j)
          (if (finite? j)
            (eq (json-pretty w j) (Ok (pretty-model (repeat w " ") "" j)))
            true))
        (Cons a (Cons (nest a b c) (Nil)))))))
