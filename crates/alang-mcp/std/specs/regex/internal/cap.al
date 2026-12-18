(namespace regex.internal)
(spec cap : (-> Int (! [] Int))
  (prop examples
    (fn ()
      (eq
        (map cap
          (Cons 0
            (Cons 7
              (Cons 1000000 (Cons 1000001 (Cons 4611686018427387903 (Nil)))))))
        (Cons 0 (Cons 7 (Cons 1000000 (Cons 1000000 (Cons 1000000 (Nil))))))))))
