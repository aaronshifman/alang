(namespace json)
(spec json-at : (-> Int Json (! [] (Option Json)))
  (prop example
    (fn ()
      (let ((a (JArr (Cons (JInt 1) (Cons (JStr "b") (Nil))))))
        (eq
          (map (fn (i) (json-at i a))
            (Cons -1 (Cons 0 (Cons 1 (Cons 2 (Nil))))))
          (Cons (None)
            (Cons (Some (JInt 1))
              (Cons (Some (JStr "b")) (Cons (None) (Nil)))))))))
  (prop is-nth (fn (xs i) (eq (json-at i (JArr xs)) (nth i xs))))
  (prop not-an-array
    (fn (j i) (match j ((JArr _) true) (_ (eq (json-at i j) (None)))))))
