(namespace regex.internal)
(spec all-nullable? : (-> (List Ast) (! [] Bool))
  (prop examples
    (fn ()
      (let ((a (lit false 97)))
        (eq
          (map all-nullable?
            (Cons (Nil)
              (Cons (Cons (AEmpty) (Cons (AEmpty) (Nil)))
                (Cons (Cons a (Cons (AEmpty) (Nil)))
                  (Cons (Cons (AEmpty) (Cons a (Nil))) (Nil))))))
          (Cons true (Cons true (Cons false (Cons false (Nil))))))))))
