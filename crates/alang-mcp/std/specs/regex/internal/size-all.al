(namespace regex.internal)
(spec size-all : (-> Int (List Ast) (! [] Int))
  (prop examples
    (fn ()
      (let ((a (lit false 97))
            (big (ARep 1000 1000 true (ARep 1000 1000 true (lit false 97)))))
        (eq
          (map (fn (p) (match p ((Pair k xs) (size-all k xs))))
            (Cons (Pair 2 (Nil))
              (Cons (Pair 0 (Cons a (Cons (AGroup 1 a) (Nil))))
                (Cons (Pair 2 (Cons a (Cons (AGroup 1 a) (Nil))))
                  (Cons (Pair 0 (Cons big (Cons big (Cons big (Nil)))))
                    (Nil))))))
          (Cons 0 (Cons 4 (Cons 8 (Cons 3000000 (Nil))))))))))
