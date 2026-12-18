(namespace json)
(law bad-path-composes
  (fn (a b k xs)
    (let ((first
            (fn (p q)
              (match (bad-path a)
                ((Some r) (Some (Cons p r)))
                ((None) (option-map (fn (r) (Cons q r)) (bad-path b)))))))
      (if (eq (bad-path (JArr (Cons a (Cons b (Nil))))) (first "[0]" "[1]"))
        (if (eq (bad-path (JObj (Cons (Pair "x" a) (Cons (Pair "y" b) (Nil)))))
              (first ".x" ".y"))
          (if (eq
                (bad-path
                  (JArr
                    (append (map (fn (x) (JInt x)) xs)
                      (Cons (JFloat (non-finite k)) (Nil)))))
                (Some
                  (Cons
                    (string-append "[" (string-append (show (length xs)) "]"))
                    (Nil))))
            (eq
              (bad-path
                (JObj
                  (append (map (fn (x) (Pair (show x) (JInt x))) xs)
                    (Cons (Pair "k" (JArr (Cons (JFloat (non-finite k)) (Nil))))
                      (Nil)))))
              (Some (Cons ".k" (Cons "[0]" (Nil)))))
            false)
          false)
        false))))
