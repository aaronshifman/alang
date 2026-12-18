(namespace json)
(law print-is-model
  (fn (a b c)
    (all (fn (j) (if (finite? j) (eq (json-print j) (Ok (print-model j))) true))
      (Cons a (Cons (nest a b c) (Nil))))))
