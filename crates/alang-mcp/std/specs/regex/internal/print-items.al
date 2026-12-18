(namespace regex.internal)
(spec print-items : (-> String (List Ast) (! [exn] String))
  (prop examples
    (fn ()
      (let ((a (lit false 97)) (b (lit false 98)))
        (list.all (fn (x) x)
          (Cons
            (eq
              (print-items ""
                (Cons (AAlt (Cons a (Cons b (Nil)))) (Cons a (Nil))))
              "(?:a|b)a")
            (Cons
              (eq (print-items "|" (Cons a (Cons b (Cons a (Nil))))) "a|b|a")
              (Cons
                (eq
                  (print-items "|" (Cons (AAlt (Cons a (Cons b (Nil)))) (Nil)))
                  "a|b")
                (Cons (eq (print-items "" (Nil)) "") (Nil))))))))))
