(namespace regex.internal)
(spec any-nullable? : (-> (List Ast) (! [] Bool))
  (prop examples
    (fn ()
      (let ((a (lit false 97)))
        (eq
          (map any-nullable?
            (Cons (Nil)
              (Cons (Cons a (Cons a (Nil)))
                (Cons (Cons a (Cons (AEmpty) (Nil)))
                  (Cons (Cons (AEmpty) (Cons a (Nil))) (Nil))))))
          (Cons false (Cons false (Cons true (Cons true (Nil))))))))))
