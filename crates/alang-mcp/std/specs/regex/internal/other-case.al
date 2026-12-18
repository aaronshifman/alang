(namespace regex.internal)
(spec other-case : (-> Int (! [] Int))
  (prop examples
    (fn ()
      (eq
        (map other-case
          (Cons 64
            (Cons 65
              (Cons 90
                (Cons 91
                  (Cons 96
                    (Cons 97 (Cons 122 (Cons 123 (Cons 233 (Nil)))))))))))
        (Cons 64
          (Cons 97
            (Cons 122
              (Cons 91
                (Cons 96
                  (Cons 65 (Cons 90 (Cons 123 (Cons 233 (Nil))))))))))))))
